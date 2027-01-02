module

public import MolecularGround.SevenDefinitions
public import MolecularGround.MainTheorems
public import MolecularGround.PositiveRegularDensityRepresentation
public import MolecularGround.Fractional.PhysicalStationaryFockRepresentation
public import MolecularGround.Fractional.TrimerObstruction
public import MolecularGround.Fractional.ExpandedMeanSolution
public meta import Lean.Elab.Command

/-!
# The proofs of the main theorems

This file imports the module that proves the theorems of `Challenge.lean`. It fails to compile
unless each main theorem exists and depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace MolecularGround.Fractional

/-- Attainment and finite bound count support at every admissible real mean. -/
public theorem physicalRealMeanAttainment : PhysicalRealMeanAttainment := by
  intro mol N hN hZ
  exact physical_real_mean_attainment mol N hN hZ

/-- The stationary normal Fock representation at every admissible real mean. -/
public theorem physicalRealMeanRepresentation : PhysicalRealMeanRepresentation := by
  intro mol N hN hZ Γ ρ ground density
  exact normal_fock_physical_representation_verified hN hZ ground density

/-- The specified trimer mixtures exclude the three named potential classes. -/
public theorem sharpUniformTrimerClass : SharpUniformTrimerClass :=
  uniformTrimerObstruction

end MolecularGround.Fractional

open Lean Elab Command in
elab "#require_standard_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let axioms ← liftCoreM <| collectAxioms name
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "{name} depends on the axiom {ax}"
  logInfo m!"{name} depends on axioms: {axioms}"

#require_standard_axioms MolecularGround.exists_ground_state
#require_standard_axioms MolecularGround.ground_states_finite
#require_standard_axioms MolecularGround.ground_states_decay
#require_standard_axioms MolecularGround.ground_density_representation
#require_standard_axioms MolecularGround.positive_regular_density_representation
#require_standard_axioms MolecularGround.Fractional.physicalRealMeanAttainment
#require_standard_axioms MolecularGround.Fractional.physicalRealMeanRepresentation
#require_standard_axioms MolecularGround.Fractional.sharpUniformTrimerClass
#require_standard_axioms MolecularGround.Fractional.physicalRealMeanOfStrictCount
#require_standard_axioms MolecularGround.Fractional.physicalRealMeanPlateau
