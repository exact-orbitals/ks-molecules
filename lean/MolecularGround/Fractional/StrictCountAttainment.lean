module

public import MolecularGround.Fractional.FockVerifiedEnergyInputs

/-! Real-mean attainment when a count at or above the mean binds strictly. -/

open MeasureTheory

public section

namespace MolecularGround.Fractional

/-- A strict drop at or above the mean suffices for the envelope identity,
bound support and normalized ground representatives of every occupied component. -/
theorem physicalAttainmentAndComponents_of_strictCount (mol : Molecule) {N : ℝ}
    (hN : 0 < N)
    (hdrop : ∃ r : ℕ, ⌈N⌉₊ ≤ r ∧ groundEnergy mol r < groundEnergy mol (r - 1)) :
    PhysicalAttainment mol N ∧
      ∀ Γ : FockEnsemble, Γ.IsGround mol N → ∀ k n,
        Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
        ∃ s : State mol n, s.IsGround ∧ ∀ σ,
          s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ :=
  physicalAttainmentAndComponents_of_strictCountComparisons mol hN
    (groundEnergy_antitone mol) hdrop (integerGroundEnergy_ratio_tendsto mol)

end MolecularGround.Fractional
