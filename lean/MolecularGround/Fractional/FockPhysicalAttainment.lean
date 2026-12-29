module

public import MolecularGround.Fractional.FockIntegerEnergyInputs
public import MolecularGround.Fractional.FockSupportingLowerBound
public import MolecularGround.Fractional.InverseStatements
public import MolecularGround.Fractional.StrictCountSecant
public import MolecularGround.Proofs.Binding
public import MolecularGround.Proofs.LocalCompactness

/-!
# Fock attainment from integer energy comparisons

The only scalar comparison inputs are monotonicity, a strict drop at or
above the mean, and vanishing energy per particle. Positive contacts bind
by the negative supporting slope. The vacuum is treated directly.
-/

open MeasureTheory Filter Topology
open scoped NNReal

public section

namespace MolecularGround.Fractional

private theorem exists_contactSectorGround (bind : Binding) (mol : Molecule) (E : ℕ → ℝ)
    (hE : ∀ n, (E n : EReal) = groundEnergy mol n) {a b : ℝ}
    (hb : b < 0) (hLower : ∀ n : ℕ, a + b * n ≤ E n) (j : ℕ)
    (hj : E j = a + b * j) : ∃ s : State mol j, s.IsGround := by
  cases j with
  | zero =>
    obtain ⟨s, hs⟩ := exists_normalizedSectorState mol 0
    exact ⟨s, hs, by rw [groundEnergy_vacuum]; simp [State.energy, Molecule.coulombEnergy]⟩
  | succ n =>
    have hlt : E (n + 1) < E n := by
      simpa using strict_drop_of_contact hb hLower (Nat.succ_pos n) hj
    have hstrict : groundEnergy mol (n + 1) < groundEnergy mol n := by
      rw [← hE, ← hE]
      exact EReal.coe_lt_coe_iff.2 hlt
    exact (bind mol n hstrict).1

/-- A strict drop at any count at or above the mean gives attainment and
ground states for the actual normalized components of every minimizer. -/
theorem physicalAttainmentAndComponents_of_strictCountComparisons (mol : Molecule) {N : ℝ}
    (hN : 0 < N) (hmono : Antitone (groundEnergy mol))
    (hdrop : ∃ r : ℕ, ⌈N⌉₊ ≤ r ∧ groundEnergy mol r < groundEnergy mol (r - 1))
    (hlimit : Tendsto (fun n : ℕ => (groundEnergy mol n).toReal / (n : ℝ)) atTop (𝓝 0)) :
    PhysicalAttainment mol N ∧
      ∀ Γ : FockEnsemble, Γ.IsGround mol N → ∀ k n,
        Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
        ∃ s : State mol n, s.IsGround ∧ ∀ σ,
          s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ := by
  obtain ⟨E, hE⟩ := exists_real_integerGroundEnergies mol
  have hmonoE : Antitone E := by
    intro i j hij
    apply EReal.coe_le_coe_iff.1
    rw [hE, hE]
    exact hmono hij
  have hdropE : ∃ r : ℕ, ⌈N⌉₊ ≤ r ∧ E r < E (r - 1) := by
    obtain ⟨r, hr, hstrict⟩ := hdrop
    refine ⟨r, hr, EReal.coe_lt_coe_iff.1 ?_⟩
    rwa [hE, hE]
  have hreal (n : ℕ) : (groundEnergy mol n).toReal = E n := by
    rw [← hE, EReal.toReal_coe]
  have hlimitE : Tendsto (fun n : ℕ => E n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [hreal] using hlimit
  obtain ⟨p, q, a, b, h⟩ :=
    exists_supportingSecant_of_strictCount E hN hmonoE hdropE hlimitE
  have bind := binding localCompactness
  obtain ⟨s, hs⟩ := exists_contactSectorGround bind mol E hE h.slope_neg h.lower p h.left_contact
  obtain ⟨r, hr⟩ := exists_contactSectorGround bind mol E hE h.slope_neg h.lower q h.right_contact
  obtain ⟨shift, hshift⟩ := exists_isCoulombShift mol
  obtain ⟨Γ, hG, hΓ, henv⟩ := h.exists_fock_ground_at_envelope hE hs hr shift hshift
  refine ⟨⟨⟨Γ, a + b * N, hG, hΓ, henv⟩, fun η hη => h.ground_hasBoundSupport hE hΓ hη⟩, ?_⟩
  intro η hη k n hk hn
  obtain ⟨e, he, hmin⟩ := hη
  have hline (n : ℕ) : ((a + b * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n :=
    (EReal.coe_le_coe_iff.2 (h.lower n)).trans_eq (hE n)
  have heq : e = a + b * N :=
    le_antisymm (hmin Γ _ hΓ) (FockEnsemble.supportingLine_le_energy he hline)
  exact h.component_ground_at_line hE (heq ▸ he) hk hn

/-- At an exposed mean, the actual normalized number components of every
minimizer are ground states of their occupied sectors. -/
theorem physicalAttainmentAndComponents_of_integerComparisons (mol : Molecule) {N : ℝ}
    (hN : 0 < N) (hmono : Antitone (groundEnergy mol))
    (hdrop : groundEnergy mol ⌈N⌉₊ < groundEnergy mol (⌈N⌉₊ - 1))
    (hlimit : Tendsto (fun n : ℕ => (groundEnergy mol n).toReal / (n : ℝ)) atTop (𝓝 0)) :
    PhysicalAttainment mol N ∧
      ∀ Γ : FockEnsemble, Γ.IsGround mol N → ∀ k n,
        Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
        ∃ s : State mol n, s.IsGround ∧ ∀ σ,
          s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ := by
  exact physicalAttainmentAndComponents_of_strictCountComparisons mol hN hmono
    ⟨⌈N⌉₊, le_rfl, hdrop⟩ hlimit

/-- Real-mean Coulomb attainment and the occupied number support, conditional
only on the three stated integer-energy comparisons. -/
theorem physicalAttainment_of_integerComparisons (mol : Molecule) {N : ℝ}
    (hN : 0 < N) (hmono : Antitone (groundEnergy mol))
    (hdrop : groundEnergy mol ⌈N⌉₊ < groundEnergy mol (⌈N⌉₊ - 1))
    (hlimit : Tendsto (fun n : ℕ => (groundEnergy mol n).toReal / (n : ℝ)) atTop (𝓝 0)) :
    PhysicalAttainment mol N :=
  (physicalAttainmentAndComponents_of_integerComparisons mol hN hmono hdrop hlimit).1

end MolecularGround.Fractional
