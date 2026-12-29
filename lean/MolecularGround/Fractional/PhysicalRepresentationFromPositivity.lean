module

public import MolecularGround.Fractional.NormalFockPhysicalRepresentation
public import MolecularGround.Fractional.DensityPositivitySmallCases

/-! The unconditional small-case producer leaves three positivity inputs
for stationary normal Fock representation. -/

public section

namespace MolecularGround.Fractional

/-- The stationary normal law and the comparison with all normal minimizers
follow from the three positivity inputs beyond the direct small cases. -/
theorem normal_fock_physical_representation_of_threePositivityInputs
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} {Γ : FockEnsemble}
    (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (descend : Descent) (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) :
    NormalFockStationaryTarget mol N ρ :=
  normal_fock_physical_representation_of_providerPositivity hN hZ
    noZeroInSmallCases_of_variationalEnergy descend formal none ground density

end MolecularGround.Fractional
