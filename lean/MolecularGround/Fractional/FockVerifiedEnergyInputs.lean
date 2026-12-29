module

public import MolecularGround.Fractional.FixedSectorFiniteRankLower
public import MolecularGround.Fractional.SectorPauliBound
public import MolecularGround.Fractional.FockPhysicalAttainment
public import MolecularGround.Fractional.FockContactDensity

/-! Verified integer-energy inputs to physical Fock attainment. -/

open Filter MeasureTheory Topology
open scoped ContDiff

public section

namespace MolecularGround.Fractional

/-- The spatial Pauli bound applies to the normalized antisymmetric compact
core used in the Coulomb variational problem. -/
theorem compactSectorProbeCap : CompactSectorProbeCap := by
  intro n ψ hψ ha hN u hu hu1
  have h := sectorProbe_pauli hu (fun σ => (hψ σ).hasH1Gradient.memLp) ha
  rw [hN, mul_one] at h
  linarith

/-- The physical integer Coulomb energies per electron tend to zero. -/
theorem integerGroundEnergy_ratio_tendsto (mol : Molecule) :
    Tendsto (fun n : ℕ => (groundEnergy mol n).toReal / (n : ℝ)) atTop (𝓝 0) :=
  integerGroundEnergy_ratio_tendsto_of_compactProbeCap mol compactSectorProbeCap

/-- At a positive mean with strict ceiling binding, there is an attaining
ensemble and every occupied normalized number component is a ground state
of its sector. -/
theorem physicalAttainmentAndComponents_of_strictCeilingDrop (mol : Molecule) {N : ℝ}
    (hN : 0 < N) (hdrop : groundEnergy mol ⌈N⌉₊ < groundEnergy mol (⌈N⌉₊ - 1)) :
    PhysicalAttainment mol N ∧
      ∀ Γ : FockEnsemble, Γ.IsGround mol N → ∀ k n,
        Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
        ∃ s : State mol n, s.IsGround ∧ ∀ σ,
          s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ :=
  physicalAttainmentAndComponents_of_integerComparisons mol hN (groundEnergy_antitone mol) hdrop
    (integerGroundEnergy_ratio_tendsto mol)

/-- Strict ceiling binding at positive mean implies attainment, the envelope
energy identity, and bound support for all minimizers. -/
theorem physicalAttainment_of_strictCeilingDrop (mol : Molecule) {N : ℝ}
    (hN : 0 < N) (hdrop : groundEnergy mol ⌈N⌉₊ < groundEnergy mol (⌈N⌉₊ - 1)) :
    PhysicalAttainment mol N :=
  (physicalAttainmentAndComponents_of_strictCeilingDrop mol hN hdrop).1

/-- Given the fixed-sector positivity inputs, every minimizer at a strictly
bound ceiling has a positive regular density of its original real mean. -/
theorem FockEnsemble.exists_regularDensity_of_strictCeilingDrop {Γ : FockEnsemble}
    {mol : Molecule} {N : ℝ} (hN : 0 < N)
    (hdrop : groundEnergy mol ⌈N⌉₊ < groundEnergy mol (⌈N⌉₊ - 1))
    (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (hΓ : Γ.IsGround mol N) :
    ∃ ρ : R3 → ℝ, Γ.HasDensity ρ ∧ PositiveRegularDensity N ρ ∧ LocallyLipschitz ρ ∧
      ContDiffOn ℝ ∞ ρ (Set.range mol.position)ᶜ ∧
      ∃ l, IsWeakLaplacian ρ l ∧ IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x) := by
  obtain ⟨hattain, hcomponents⟩ := physicalAttainmentAndComponents_of_strictCeilingDrop mol hN hdrop
  have hMean : Γ.HasMean N := by
    obtain ⟨E, hE, _⟩ := hΓ
    exact hE.1
  exact FockEnsemble.exists_regularContactDensity (binding localCompactness)
    small descent formal none hMean hN (hattain.2 Γ hΓ) (hcomponents Γ hΓ)

/-- The regular positive representative agrees almost everywhere with a
given density of the minimizing ensemble. -/
theorem FockEnsemble.exists_regularDensity_representative_of_strictCeilingDrop {Γ : FockEnsemble}
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} (hN : 0 < N)
    (hdrop : groundEnergy mol ⌈N⌉₊ < groundEnergy mol (⌈N⌉₊ - 1))
    (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (hΓ : Γ.IsGround mol N) (hρ : Γ.HasDensity ρ) :
    ∃ ρ' : R3 → ℝ, ρ' =ᵐ[volume] ρ ∧ PositiveRegularDensity N ρ' ∧ LocallyLipschitz ρ' ∧
      ContDiffOn ℝ ∞ ρ' (Set.range mol.position)ᶜ ∧
      ∃ l, IsWeakLaplacian ρ' l ∧ IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ' x) := by
  obtain ⟨hattain, hcomponents⟩ := physicalAttainmentAndComponents_of_strictCeilingDrop mol hN hdrop
  have hMean : Γ.HasMean N := by
    obtain ⟨E, hE, _⟩ := hΓ
    exact hE.1
  exact FockEnsemble.exists_regularContactDensity_representative (binding localCompactness)
    small descent formal none hMean hN (hattain.2 Γ hΓ) hρ (hcomponents Γ hΓ)

end MolecularGround.Fractional
