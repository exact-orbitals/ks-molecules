module

public import MolecularGround.Fractional.TerminalDensityFormalSolutions
public import MolecularGround.Analysis.CommonWeight
public import MolecularGround.Analysis.OneElectronLevels
public import MolecularGround.Proofs.ConeExpansion
public import MolecularGround.Proofs.KernelEstimate

/-! The unconditional one-electron terminal producer from the pinned cone
analysis. -/

open MeasureTheory

public section

namespace MolecularGround.Fractional

/-- The pinned expansion theorem with its actual weighted estimates,
compactness, common weight, and kernel estimate. -/
theorem coneExpansion_for_terminal : ConeExpansion :=
  coneExpansion weightedIdentity localCompactness (stayingEstimate weightedIdentity)
    (slowVariation weightedIdentity)
    (commonWeight (escapeExists weightedIdentity) ionAtInfinity_for_descent
      (oneElectronLevels localCompactness))
    (kernelEstimate weightedIdentity localCompactness)

/-- The one-electron terminal branch of the zero-to-formal-solution argument. -/
theorem groupFromOne_verified : GroupFromOne :=
  groupFromOne_of_coneExpansion coneExpansion_for_terminal

/-- With the one-electron producer checked, giving a formal solution is
equivalent to doing so in the terminal two-electron case. -/
theorem zeroGivesFormalSolution_iff_actualTwoStay :
    ZeroGivesFormalSolution ↔ TwoStayGivesFormalSolution :=
  zeroGivesFormalSolution_iff_twoStay coneExpansion_for_terminal

/-- The checked one-electron producer and a terminal two-electron
contradiction give fixed-sector positivity under the exact descent input. -/
theorem exists_positive_representative_of_twoStayNoZeroAway (noGroup : NoGroupSolutionAway)
    (noTwo : TwoStayNoZeroAway) (escape : ExistsPartialEscapeAtZero) {mol : Molecule} {n : ℕ}
    (hbind : groundEnergy mol (n + 1) < groundEnergy mol n) {ρ : R3 → ℝ}
    (hρ : IsGroundDensity mol (n + 1) ρ) :
    ∃ r, r =ᵐ[volume] ρ ∧ IsRegularDensity mol (n + 1) r ∧ ∀ x, 0 < r x :=
  exists_positive_representative_of_terminal
    (terminalNoZeroAway_of_group_and_two groupFromOne_verified noGroup noTwo)
    (descent_of_existsPartialEscapeAtZero escape) hbind hρ

/-- Stationary representation at admissible real mean, with the
one-electron terminal producer and its cone input discharged. -/
theorem normal_fock_physical_representation_of_actualTwoStay
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} {Γ : FockEnsemble}
    (hN : 0 < N) (hZ : N ≤ totalCharge mol) (escape : ExistsPartialEscapeAtZero)
    (two : TwoStayGivesFormalSolution) (none : NoFormalSolution)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) : NormalFockStationaryTarget mol N ρ :=
  normal_fock_physical_representation_of_twoStay hN hZ escape coneExpansion_for_terminal two none ground density

end MolecularGround.Fractional
