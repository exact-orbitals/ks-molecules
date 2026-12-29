module

public import MolecularGround.Fractional.PairSecondExpansionAtDensityZero
public import MolecularGround.Joins.FormalSolutions
public import MolecularGround.Proofs.CompleteEscape
public import MolecularGround.Proofs.Continuum
public import MolecularGround.Proofs.FastContinuation
public import MolecularGround.Proofs.NoZeroOnAllLevels
public import MolecularGround.Proofs.OneJump
public import MolecularGround.Proofs.ReducedInverse
public import MolecularGround.Proofs.RootSystems
public import MolecularGround.Proofs.ZeroOnAllLevels

/-! The pinned escape and formal-solution exclusions leave only global
continuation of the second pair expansion in the real-mean caller. -/

public section

namespace MolecularGround.Fractional

/-- Complete escape is excluded by the pinned fast continuation proof. -/
theorem noCompleteEscape_verified : NoCompleteEscape :=
  noCompleteEscape fastContinuation

/-- The pinned propagation and continuum arguments exclude formal solutions. -/
theorem noFormalSolution_verified : NoFormalSolution := by
  have levels := oneElectronLevels localCompactness
  have inverse := reducedInverse localCompactness
  exact no_formal_solution
    (zeroOnAllLevels levels inverse (rootSystems levels inverse) (oneJump levels inverse))
    (noZeroOnAllLevels (continuum localCompactness inverse levels) levels inverse)

/-- The physical stationary normal Fock representation follows once the
actual second pair expansion can be continued to a formal solution. -/
theorem normal_fock_physical_representation_of_pairContinuation
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} {Γ : FockEnsemble}
    (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (continuation : PairSecondExpansionGivesSingleSolution)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) :
    NormalFockStationaryTarget mol N ρ :=
  normal_fock_physical_representation_of_actualTwoStay hN hZ
    (existsPartialEscapeAtZero_of_noCompleteEscape noCompleteEscape_verified)
    (twoStayGivesFormalSolution_of_singleFromTwo
      (singleFromTwo_of_secondExpansionContinuation
        (noCompleteEscapeAtPairZero_of_noCompleteEscape noCompleteEscape_verified) continuation))
    noFormalSolution_verified ground density

end MolecularGround.Fractional
