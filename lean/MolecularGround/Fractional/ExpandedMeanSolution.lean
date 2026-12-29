module

public import MolecularGround.Fractional.StrictCountPhysicalRepresentation
public import MolecularGround.Fractional.ExpandedMeanPlateau

open scoped ENNReal

public section

namespace MolecularGround.Fractional

/-- A strict energy drop at some count at or above the mean gives physical attainment
and a stationary normal representation of every supplied minimizing density. -/
theorem physicalRealMeanOfStrictCount (mol : Molecule) (N : ℝ)
    (hN : 0 < N)
    (hdrop : ∃ r : ℕ, ⌈N⌉₊ ≤ r ∧ groundEnergy mol r < groundEnergy mol (r - 1)) :
    PhysicalAttainment mol N ∧
      ∀ (Γ : FockEnsemble) (ρ : R3 → ℝ),
        Γ.IsGround mol N → Γ.HasDensity ρ → NormalFockStationaryTarget mol N ρ :=
  physical_real_mean_of_strictCount mol N hN hdrop

/-- With no strict energy drop at any count at or above the mean, the integer
energy floor determines the fixed-mean infimum and the threshold attainment criterion. -/
theorem physicalRealMeanPlateau (mol : Molecule) (N : ℝ) (hN : 0 < N)
    (hflat : ¬ ∃ q : ℕ, ⌈N⌉₊ ≤ q ∧ groundEnergy mol q < groundEnergy mol (q - 1)) :
    integerEnergyEnvelope mol N = (⨅ n, groundEnergy mol n) ∧
    (⨅ e : {e : ℝ // ∃ Γ : FockEnsemble, Γ.HasEnergy mol N e}, (e.val : EReal)) =
      integerEnergyEnvelope mol N ∧
    ((∃ Γ : FockEnsemble, Γ.IsGround mol N) ↔
      ∃ n : ℕ, ⌈N⌉₊ ≤ n ∧ ∃ r : State mol n, r.IsGround) ∧
    ∀ Γ : FockEnsemble, Γ.IsGround mol N → ∃ n : ℕ, ⌈N⌉₊ ≤ n ∧ Γ.blockWeight n ≠ 0 ∧
      groundEnergy mol n = groundEnergy mol (n - 1) ∧ ∃ r : State mol n, r.IsGround :=
  physical_real_mean_plateau mol N hN hflat

end MolecularGround.Fractional
