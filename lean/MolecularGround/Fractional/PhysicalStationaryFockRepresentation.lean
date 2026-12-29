module

public import MolecularGround.Fractional.DensityPositivityFromPairContinuation
public import MolecularGround.Fractional.TerminalTwoElectronSolution

/-! The stationary normal Fock representation using the concrete pinned
positivity producers. -/

public section

namespace MolecularGround.Fractional

/-- A density of an interacting Coulomb Fock minimizer at an admissible
positive real mean has the stationary normal noninteracting representation. -/
theorem normal_fock_physical_representation_verified
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} {Γ : FockEnsemble}
    (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) :
    NormalFockStationaryTarget mol N ρ :=
  normal_fock_physical_representation_of_actualTwoStay hN hZ
    (existsPartialEscapeAtZero_of_noCompleteEscape noCompleteEscape_verified)
    (twoStayGivesFormalSolution_of_singleFromTwo
      (singleFromTwo_of_pairZero (noCompleteEscapeAtPairZero_of_noCompleteEscape noCompleteEscape_verified)))
    noFormalSolution_verified ground density

end MolecularGround.Fractional
