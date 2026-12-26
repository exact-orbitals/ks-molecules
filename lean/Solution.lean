module

public import MolecularGround.MainTheorems
public meta import Lean.Elab.Command

/-!
# The proofs of the main theorems

This file imports the module that proves the theorems of `Challenge.lean`. It fails to compile
unless each main theorem exists and depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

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
