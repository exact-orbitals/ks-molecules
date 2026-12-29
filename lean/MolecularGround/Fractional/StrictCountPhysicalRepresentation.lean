module

public import MolecularGround.Fractional.StrictCountAttainment
public import MolecularGround.Fractional.DensityPositivityFromPairContinuation
public import MolecularGround.Fractional.TerminalTwoElectronSolution

/-! The fixed-mean physical theorem through any strictly bound count. -/

public section

namespace MolecularGround.Fractional

/-- A strict drop at or above the positive mean gives interacting attainment
and, for every minimizing density, one stationary normal determinant law
minimizing at all valid shifts. The ceiling itself need not bind. -/
theorem physical_real_mean_of_strictCount (mol : Molecule) (N : ℝ)
    (hN : 0 < N)
    (hdrop : ∃ r : ℕ, ⌈N⌉₊ ≤ r ∧ groundEnergy mol r < groundEnergy mol (r - 1)) :
    PhysicalAttainment mol N ∧
      ∀ (Γ : FockEnsemble) (ρ : R3 → ℝ),
        Γ.IsGround mol N → Γ.HasDensity ρ → NormalFockStationaryTarget mol N ρ := by
  obtain ⟨hattain, hcomponents⟩ := physicalAttainmentAndComponents_of_strictCount mol hN hdrop
  refine ⟨hattain, ?_⟩
  intro Γ ρ ground density
  have hMean : Γ.HasMean N := by
    obtain ⟨E, hE, _⟩ := ground
    exact hE.1
  have hformal := zeroGivesFormalSolution_iff_actualTwoStay.mpr
    (twoStayGivesFormalSolution_of_singleFromTwo
      (singleFromTwo_of_pairZero
        (noCompleteEscapeAtPairZero_of_noCompleteEscape noCompleteEscape_verified)))
  obtain ⟨r, hae, hr, hLip, hSmooth, l, hl, hlb⟩ :=
    FockEnsemble.exists_regularContactDensity_representative (binding localCompactness)
      noZeroInSmallCases_of_variationalEnergy
      (descent_of_noCompleteEscape noCompleteEscape_verified) hformal
      noFormalSolution_verified hMean hN (hattain.2 Γ ground) density (hcomponents Γ ground)
  obtain ⟨X, T, v, g, F, ε, _, hequations, hinv, _, _⟩ := hr.exists_closedInverse
  obtain ⟨v', _, hinv', horbitals, hreg⟩ :=
    hequations.regular_closedInverse hinv hr hLip hSmooth hl hlb
  exact (hinv'.physicalRepresentation hae hr.continuous hr.positive horbitals hreg).normal_stationary

end MolecularGround.Fractional
