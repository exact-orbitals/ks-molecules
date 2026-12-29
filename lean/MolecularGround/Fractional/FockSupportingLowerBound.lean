module

public import MolecularGround.Fractional.FockSectorWitness
public import MolecularGround.Fractional.FockAttainmentFromContacts

/-!
# The supporting lower bound for Coulomb Fock ensembles

The finite shifted trace and finite mean give convergent real series.
Subtract the affine reference series to obtain nonnegative excesses.
-/

open MeasureTheory
open scoped ENNReal NNReal

public noncomputable section

namespace MolecularGround.Fractional

namespace FockEnsemble

/-- Probability carried by one number component of one ensemble entry. -/
def componentMassPair (Γ : FockEnsemble) (j : ℕ × ℕ) : ℝ :=
  (Γ.weight j.1 : ℝ) * sectorNormSq ((Γ.vector j.1).wave j.2)

private theorem componentMass_nonneg (Γ : FockEnsemble) (j : ℕ × ℕ) :
    0 ≤ componentMassPair Γ j :=
  mul_nonneg (NNReal.coe_nonneg _) (sectorNormSq_nonneg _)

private theorem componentMass_ofReal (Γ : FockEnsemble) (j : ℕ × ℕ) :
    ENNReal.ofReal (componentMassPair Γ j) =
      (Γ.weight j.1 : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ((Γ.vector j.1).wave j.2)) := by
  unfold componentMassPair
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

private theorem componentMass_total (Γ : FockEnsemble) :
    HasSum (componentMassPair Γ) 1 := by
  have hrow (k : ℕ) : HasSum (fun n => componentMassPair Γ (k,n)) (Γ.weight k : ℝ) := by
    simpa only [componentMassPair, mul_one] using ((Γ.vector k).normalized.mul_left (Γ.weight k : ℝ))
  have hs : Summable (componentMassPair Γ) := by
    refine (summable_prod_of_nonneg (componentMass_nonneg Γ)).2
      ⟨fun k => (hrow k).summable, ?_⟩
    have heq : (fun k => ∑' n, componentMassPair Γ (k,n)) = fun k => (Γ.weight k : ℝ) :=
      funext fun k => (hrow k).tsum_eq
    rw [heq]
    exact Γ.normalized.summable
  rw [← (hs.hasSum.prod_fiberwise hrow).unique Γ.normalized]
  exact hs.hasSum

private theorem hasSum_of_ofReal_tsum_eq {ι : Type*} {f : ι → ℝ} {T : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hT : 0 ≤ T) (he : (∑' i, ENNReal.ofReal (f i)) = ENNReal.ofReal T) :
    HasSum f T := by
  have hfin : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
  have hs := ENNReal.hasSum_toReal hfin
  have heq := ENNReal.tsum_toReal_eq (f := fun i => ENNReal.ofReal (f i))
    (fun _ => ENNReal.ofReal_ne_top)
  rw [he, ENNReal.toReal_ofReal hT] at heq
  rw [← heq] at hs
  simpa only [ENNReal.toReal_ofReal (hf _)] using hs

private theorem componentMass_mean {Γ : FockEnsemble} {N : ℝ} (hN : Γ.HasMean N) :
    HasSum (fun j : ℕ × ℕ => componentMassPair Γ j * (j.2 : ℝ)) N := by
  apply hasSum_of_ofReal_tsum_eq (fun j => mul_nonneg (componentMass_nonneg Γ j) (Nat.cast_nonneg _)) hN.1
  calc
    _ = ∑' k : ℕ, ∑' n : ℕ, (n : ℝ≥0∞) * ((Γ.weight k : ℝ≥0∞) *
        ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n))) := by
      rw [tsum_prod']
      refine tsum_congr fun k => tsum_congr fun n => ?_
      rw [ENNReal.ofReal_mul (componentMass_nonneg Γ (k,n)), ENNReal.ofReal_natCast,
        componentMass_ofReal, mul_comm]
    _ = ∑' n : ℕ, (n : ℝ≥0∞) * Γ.blockWeight n := by
      rw [tsum_comm]
      simp only [blockWeight, ENNReal.tsum_mul_left]
    _ = _ := hN.2

private theorem componentMass_pos {Γ : FockEnsemble} {j : ℕ × ℕ} (h : componentMassPair Γ j ≠ 0) :
    Γ.weight j.1 ≠ 0 ∧ 0 < sectorNormSq ((Γ.vector j.1).wave j.2) := by
  unfold componentMassPair at h
  have h' := not_or.mp (mt mul_eq_zero.mpr h)
  exact ⟨fun he => h'.1 (by simp [he]), (sectorNormSq_nonneg _).lt_of_ne' h'.2⟩

/-- Subtract the affine reference from the finite shifted energy series.
The same witness family gives every positive component's exact excess. -/
theorem exists_componentExcess_hasSum {Γ : FockEnsemble} {mol : Molecule}
    {N E a b : ℝ} (hΓ : Γ.HasEnergy mol N E)
    (hline : ∀ n : ℕ, ((a + b * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n) :
    ∃ s : ℕ → (n : ℕ) → State mol n,
      (∀ k n, Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
        (s k n).IsNormalized ∧ ∀ σ,
          (s k n).ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ) ∧
      (∀ j : ℕ × ℕ, 0 ≤ componentMassPair Γ j * ((s j.1 j.2).energy - (a + b * j.2))) ∧
      HasSum (fun j : ℕ × ℕ => componentMassPair Γ j * ((s j.1 j.2).energy - (a + b * j.2)))
        (E - (a + b * N)) := by
  obtain ⟨hmean, shift, hshift, htotal₀, htotal⟩ := hΓ
  have hfin : Γ.shiftedEnergy mol shift ≠ ⊤ := htotal ▸ ENNReal.ofReal_ne_top
  obtain ⟨s, hwave, htrace⟩ := exists_normalizedComponentFamily hfin
  let v (j : ℕ × ℕ) := componentMassPair Γ j * ((s j.1 j.2).energy + shift * j.2)
  have hv (j : ℕ × ℕ) : 0 ≤ v j := by
    by_cases hj : componentMassPair Γ j = 0
    · simp [v, hj]
    · obtain ⟨hk, hn⟩ := componentMass_pos hj
      have hs := (hwave _ _ hk hn).1
      have hs' : sectorNormSq (s j.1 j.2).ψ = 1 := hs
      have h := hshift.2 j.2 (s j.1 j.2)
      rw [hs', mul_one] at h
      exact mul_nonneg (componentMass_nonneg Γ j) h
  have hvSum : HasSum v (E + shift * N) := by
    apply hasSum_of_ofReal_tsum_eq hv htotal₀
    rw [← htotal, htrace, tsum_prod']
    refine tsum_congr fun k => tsum_congr fun n => ?_
    rw [show v (k,n) = componentMassPair Γ (k,n) * ((s k n).energy + shift * n) from rfl,
      ENNReal.ofReal_mul (componentMass_nonneg Γ (k,n)), componentMass_ofReal]
  have hreference : HasSum (fun j : ℕ × ℕ => componentMassPair Γ j * (a + (b + shift) * j.2))
      (a + (b + shift) * N) := by
    have h := ((componentMass_total Γ).mul_left a).add ((componentMass_mean hmean).mul_left (b + shift))
    rw [mul_one] at h
    exact h.congr_fun fun j => by ring
  refine ⟨s, hwave, ?_, ?_⟩
  · intro j
    by_cases hj : componentMassPair Γ j = 0
    · rw [hj, zero_mul]
    · obtain ⟨hk, hn⟩ := componentMass_pos hj
      have hs := (hwave _ _ hk hn).1
      have hle : a + b * j.2 ≤ (s j.1 j.2).energy := EReal.coe_le_coe_iff.1
        ((hline j.2).trans (iInf_le _ (⟨s j.1 j.2, hs⟩ : {u : State mol j.2 // u.IsNormalized})))
      exact mul_nonneg (componentMass_nonneg Γ j) (sub_nonneg.mpr hle)
  · have h : HasSum (fun j : ℕ × ℕ => componentMassPair Γ j * ((s j.1 j.2).energy - (a + b * j.2)))
        (E + shift * N - (a + (b + shift) * N)) :=
      (hvSum.sub hreference).congr_fun fun j => by dsimp [v]; ring
    rwa [show E + shift * N - (a + (b + shift) * N) = E - (a + b * N) by ring] at h

/-- Every finite-energy Fock ensemble lies at or above the supporting line. -/
theorem supportingLine_le_energy {Γ : FockEnsemble} {mol : Molecule}
    {N E a b : ℝ} (hΓ : Γ.HasEnergy mol N E)
    (hline : ∀ n : ℕ, ((a + b * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n) :
    a + b * N ≤ E := by
  obtain ⟨s, -, h0, hsum⟩ := exists_componentExcess_hasSum hΓ hline
  apply sub_nonneg.mp
  rw [← hsum.tsum_eq]
  exact tsum_nonneg h0

/-- Equality on the supporting line gives the zero component-excess
certificate consumed by the sector-ground support theorem. -/
theorem exists_zero_componentExcess {Γ : FockEnsemble} {mol : Molecule}
    {N a b : ℝ} (hΓ : Γ.HasEnergy mol N (a + b * N))
    (hline : ∀ n : ℕ, ((a + b * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n) :
    ∃ s : ℕ → (n : ℕ) → State mol n,
      (∀ k n, Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
        (s k n).IsNormalized ∧ ∀ σ,
          (s k n).ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ) ∧
      (∑' k, ∑' n, (Γ.weight k : ℝ≥0∞) *
        ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) *
        ENNReal.ofReal ((s k n).energy - (a + b * n))) = 0 := by
  obtain ⟨s, hwave, h0, hsum⟩ := exists_componentExcess_hasSum hΓ hline
  rw [sub_self] at hsum
  refine ⟨s, hwave, ?_⟩
  have h := ENNReal.ofReal_tsum_of_nonneg h0 hsum.summable
  rw [hsum.tsum_eq, ENNReal.ofReal_zero, tsum_prod'] at h
  refine (Eq.trans ?_ h.symm)
  refine tsum_congr fun k => tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (componentMass_nonneg Γ (k,n)), componentMass_ofReal]

end FockEnsemble

private theorem IsSupportingSecant.line_le_groundEnergy {mol : Molecule} {E : ℕ → ℝ}
    {N a b : ℝ} {p q : ℕ} (h : IsSupportingSecant E N p q a b)
    (hE : ∀ n : ℕ, (E n : EReal) = groundEnergy mol n) (n : ℕ) :
    ((a + b * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n :=
  (EReal.coe_le_coe_iff.2 (h.lower n)).trans_eq (hE n)

/-- A Fock ensemble with energy on the certified line has an actual
normalized ground-state witness for every occupied component. -/
theorem IsSupportingSecant.component_ground_at_line {mol : Molecule} {E : ℕ → ℝ}
    {N a b : ℝ} {p q : ℕ} (h : IsSupportingSecant E N p q a b)
    (hE : ∀ n : ℕ, (E n : EReal) = groundEnergy mol n) {Γ : FockEnsemble}
    (hΓ : Γ.HasEnergy mol N (a + b * N)) {k n : ℕ}
    (hk : Γ.weight k ≠ 0) (hn : 0 < sectorNormSq ((Γ.vector k).wave n)) :
    ∃ s : State mol n, s.IsGround ∧ ∀ σ,
      s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ := by
  obtain ⟨s, hs, hex⟩ := FockEnsemble.exists_zero_componentExcess hΓ (h.line_le_groundEnergy hE)
  exact ⟨s k n, Γ.component_ground_of_zero_excess mol E a b hE h.lower s hs hex k n hk hn⟩

/-- Vanishing component excess forces vanishing count excess, so all occupied
counts lie in the finite, strictly bound contact support. -/
theorem IsSupportingSecant.hasBoundSupport_at_line {mol : Molecule} {E : ℕ → ℝ}
    {N a b : ℝ} {p q : ℕ} (h : IsSupportingSecant E N p q a b)
    (hE : ∀ n : ℕ, (E n : EReal) = groundEnergy mol n) {Γ : FockEnsemble}
    (hΓ : Γ.HasEnergy mol N (a + b * N)) : HasBoundSupport Γ mol := by
  obtain ⟨s, hs, hex⟩ := FockEnsemble.exists_zero_componentExcess hΓ (h.line_le_groundEnergy hE)
  apply h.hasBoundSupport_of_zero_excess hE Γ
  apply tsum_eq_zero_iff.2
  intro n
  by_cases hn : Γ.blockWeight n = 0
  · simp [hn]
  · obtain ⟨k, hk, hn'⟩ := (Γ.blockWeight_ne_zero_iff n).1 hn
    have he := tsum_eq_zero_iff.1 (tsum_eq_zero_iff.1 hex k) n
    have hmass : (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) ≠ 0 :=
      mul_ne_zero (ENNReal.coe_ne_zero.mpr hk) (by simp [hn'])
    have hupper := sub_nonpos.mp (ENNReal.ofReal_eq_zero.1 ((mul_eq_zero.1 he).resolve_left hmass))
    have hS := (Γ.component_ground_of_zero_excess mol E a b hE h.lower s hs hex k n hk hn').1
    have henergy : (s k n).energy = E n := EReal.coe_eq_coe_iff.1 (hS.2.trans (hE n).symm)
    rw [henergy] at hupper
    rw [le_antisymm hupper (h.lower n), sub_self, ENNReal.ofReal_zero, mul_zero]

/-- The constructed two-contact ensemble is ground once its two normalized
contact ground states and a valid Coulomb shift are supplied. -/
theorem IsSupportingSecant.exists_fock_ground_at_envelope {mol : Molecule} {E : ℕ → ℝ}
    {N a b : ℝ} {p q : ℕ} (h : IsSupportingSecant E N p q a b)
    (hE : ∀ n : ℕ, (E n : EReal) = groundEnergy mol n)
    {s : State mol p} {r : State mol q} (hs : s.IsGround) (hr : r.IsGround)
    (shift : ℝ) (hshift : IsCoulombShift mol shift) :
    ∃ Γ : FockEnsemble, Γ.IsGround mol N ∧ Γ.HasEnergy mol N (a + b * N) ∧
      ((a + b * N : ℝ) : EReal) = integerEnergyEnvelope mol N := by
  have hsp := sectorShiftedEnergy_eq_of_state (shift := shift) s (fun _ => .rfl)
  have hsq := sectorShiftedEnergy_eq_of_state (shift := shift) r (fun _ => .rfl)
  rw [show sectorNormSq s.ψ = 1 from hs.1, mul_one] at hsp
  rw [show sectorNormSq r.ψ = 1 from hr.1, mul_one] at hsq
  obtain ⟨Γ, hΓ, henv⟩ := h.exists_fock_at_envelope hE hs hr shift hshift hsp hsq
  exact ⟨Γ, ⟨_, hΓ, fun _ _ hη => FockEnsemble.supportingLine_le_energy hη
    (h.line_le_groundEnergy hE)⟩, hΓ, henv⟩

/-- Every minimizer has the same exposed energy as the contact mixture and
therefore has finite, strictly bound number support. -/
theorem IsSupportingSecant.ground_hasBoundSupport {mol : Molecule} {E : ℕ → ℝ}
    {N a b : ℝ} {p q : ℕ} (h : IsSupportingSecant E N p q a b)
    (hE : ∀ n : ℕ, (E n : EReal) = groundEnergy mol n)
    {Γ η : FockEnsemble} (hΓ : Γ.HasEnergy mol N (a + b * N))
    (hη : η.IsGround mol N) : HasBoundSupport η mol := by
  obtain ⟨F, hF, hmin⟩ := hη
  have heq : F = a + b * N := le_antisymm (hmin Γ _ hΓ)
    (FockEnsemble.supportingLine_le_energy hF (h.line_le_groundEnergy hE))
  exact h.hasBoundSupport_at_line hE (heq ▸ hF)

end MolecularGround.Fractional
