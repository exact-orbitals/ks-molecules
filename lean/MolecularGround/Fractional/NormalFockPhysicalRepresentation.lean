module

public import MolecularGround.Fractional.FockConditionalRepresentation
public import MolecularGround.Fractional.NormalFockStationaryTarget
public import MolecularGround.Fractional.SectorActualClosure

/-! Stationary normal Fock representation for physical ground densities. -/

public section

namespace MolecularGround.Fractional

/-- A physical matrix representation realizes the full stationary normal
Fock target by the actual sector closure laws at all valid shifts. -/
theorem PhysicalRepresentation.normal_stationary
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} (h : PhysicalRepresentation mol N ρ) :
    NormalFockStationaryTarget mol N ρ :=
  h.normal_stationary_of_closure fun _ _ hv hs => SectorRecovery.ClosureLaws.actual_add_one hv hs

/-- A minimizing Coulomb density at a positive mean up to the nuclear
charge admits the stationary normal Fock representation, given the
fixed-sector positivity theorems. The stationary law works at every valid
shift. Competing normal minimizers have finite kinetic energy in their
original waves, and their potentials agree almost everywhere up to a constant. -/
theorem normal_fock_physical_representation_of_providerPositivity
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} {Γ : FockEnsemble}
    (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) :
    NormalFockStationaryTarget mol N ρ :=
  (physical_representation_of_providerPositivity hN hZ small descent formal none ground density).normal_stationary

end MolecularGround.Fractional
