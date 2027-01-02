module

public import Solution
public meta import Lean.Elab.Command

/-!
Reports and checks the axioms of all ten Comparator theorems. Run it with
`lake env lean scripts/check_axioms.lean`.
-/

open Lean Meta Elab Command

run_cmd liftTermElabM do
  for t in [`MolecularGround.exists_ground_state, `MolecularGround.ground_states_finite,
      `MolecularGround.ground_states_decay, `MolecularGround.ground_density_representation,
      `MolecularGround.positive_regular_density_representation,
      `MolecularGround.Fractional.physicalRealMeanAttainment,
      `MolecularGround.Fractional.physicalRealMeanRepresentation,
      `MolecularGround.Fractional.sharpUniformTrimerClass,
      `MolecularGround.Fractional.physicalRealMeanOfStrictCount,
      `MolecularGround.Fractional.physicalRealMeanPlateau] do
    let axioms ← collectAxioms t
    logInfo m!"{t.replacePrefix `MolecularGround .anonymous} uses the axioms {axioms.toList}"
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{t} uses the axiom {a}"
