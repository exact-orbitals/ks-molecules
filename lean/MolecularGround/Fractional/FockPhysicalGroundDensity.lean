module

public import MolecularGround.Fractional.FockVerifiedEnergyInputs
public import MolecularGround.Fractional.SectorLocalizedCore

/-! Real-mean Fock attainment and the physical density input up to neutral charge. -/

open MeasureTheory
open scoped ContDiff

public section

namespace MolecularGround.Fractional

/-- At every positive admissible mean, the predecessor of the ceiling lies
strictly below the nuclear charge, including at integral neutral mass. -/
theorem groundEnergy_strictCeilingDrop_of_le_totalCharge (mol : Molecule) {N : ℝ}
    (hN : 0 < N) (hZ : N ≤ totalCharge mol) :
    groundEnergy mol ⌈N⌉₊ < groundEnergy mol (⌈N⌉₊ - 1) := by
  have hceil : 0 < ⌈N⌉₊ := Nat.ceil_pos.mpr hN
  have hsucc : ⌈N⌉₊ - 1 + 1 = ⌈N⌉₊ := Nat.sub_add_cancel hceil
  have hpred : ((⌈N⌉₊ - 1 : ℕ) : ℝ) < N :=
    Nat.lt_ceil.mp (by omega)
  have hcharge : ((⌈N⌉₊ - 1 : ℕ) : ℝ) < mol.totalCharge := hpred.trans_le hZ
  simpa only [hsucc] using groundEnergy_strictBinding mol (⌈N⌉₊ - 1) hcharge

/-- The interacting Fock minimum is attained, equals the integer convex
envelope, and has bound count support for every minimizer. -/
theorem physical_real_mean_attainment (mol : Molecule) (N : ℝ)
    (hN : 0 < N) (hZ : N ≤ totalCharge mol) : PhysicalAttainment mol N :=
  physicalAttainment_of_strictCeilingDrop mol hN
    (groundEnergy_strictCeilingDrop_of_le_totalCharge mol hN hZ)

/-- Every occupied normalized number component of a minimizing Fock
ensemble at an admissible mean is a ground state of its sector. -/
theorem FockEnsemble.exists_normalizedGroundComponent {Γ : FockEnsemble}
    {mol : Molecule} {N : ℝ} (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (hΓ : Γ.IsGround mol N) (k n : ℕ)
    (hk : Γ.weight k ≠ 0) (hn : 0 < sectorNormSq ((Γ.vector k).wave n)) :
    ∃ s : State mol n, s.IsGround ∧ ∀ σ,
      s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ :=
  (physicalAttainmentAndComponents_of_strictCeilingDrop mol hN
    (groundEnergy_strictCeilingDrop_of_le_totalCharge mol hN hZ)).2 Γ hΓ k n hk hn

/-- The fixed-sector positivity results give a positive regular density
for each minimizing Fock ensemble at an admissible real mean. -/
theorem FockEnsemble.exists_regularPhysicalDensity {Γ : FockEnsemble}
    {mol : Molecule} {N : ℝ} (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (hΓ : Γ.IsGround mol N) :
    ∃ ρ : R3 → ℝ, Γ.HasDensity ρ ∧ PositiveRegularDensity N ρ ∧ LocallyLipschitz ρ ∧
      ContDiffOn ℝ ∞ ρ (Set.range mol.position)ᶜ ∧
      ∃ l, IsWeakLaplacian ρ l ∧ IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x) :=
  FockEnsemble.exists_regularDensity_of_strictCeilingDrop hN
    (groundEnergy_strictCeilingDrop_of_le_totalCharge mol hN hZ) small descent formal none hΓ

/-- Any density of a minimizing Fock ensemble at an admissible real mean
agrees almost everywhere with the positive regular representative. -/
theorem FockEnsemble.exists_regularPhysicalDensity_representative {Γ : FockEnsemble}
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (hΓ : Γ.IsGround mol N) (hρ : Γ.HasDensity ρ) :
    ∃ ρ' : R3 → ℝ, ρ' =ᵐ[volume] ρ ∧ PositiveRegularDensity N ρ' ∧ LocallyLipschitz ρ' ∧
      ContDiffOn ℝ ∞ ρ' (Set.range mol.position)ᶜ ∧
      ∃ l, IsWeakLaplacian ρ' l ∧ IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ' x) :=
  FockEnsemble.exists_regularDensity_representative_of_strictCeilingDrop hN
    (groundEnergy_strictCeilingDrop_of_le_totalCharge mol hN hZ) small descent formal none hΓ hρ

end MolecularGround.Fractional
