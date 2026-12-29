# Lean

[STATEMENT.md](../STATEMENT.md) states the four fixed-integer and five fractional-mean
results. [SCOPE.md](../SCOPE.md) maps the statements to the Lean definitions and theorems.

`Challenge.lean` imports only Mathlib and contains all nine theorem statements. It uses one
deliberate `sorry` for each theorem so that the Comparator can check the statements against
the proofs in `Solution.lean`.

| File | Content |
| --- | --- |
| `MolecularGround/SevenDefinitions.lean` | The shared definitions for the integer and fractional theorems. It imports only Mathlib |
| `MolecularGround/MainDefinitions.lean` | Re-exports the shared definitions for existing imports |
| `MolecularGround/MainTheorems.lean` | `exists_ground_state`, `ground_states_finite`, `ground_states_decay` and `ground_density_representation` |
| `MolecularGround/Fractional/` | The real-mean attainment, stationary Fock representation, trimer, strict-count and plateau proofs |
| `MolecularGround/Statements/` | The statements that the parts of the proof give each other |
| `MolecularGround/Joins/` | Proofs that join these statements |
| `MolecularGround/Proofs/` | Proofs of statements from `Statements/`: `WeightedIdentity.lean`, `EscapeExists.lean`, `SlowVariation.lean`, `StayingEstimate.lean`, `LocalCompactness.lean`, `IonAtInfinity.lean`, `FastContinuation.lean`, `Binding.lean`, `HalfPlane.lean`, `DensityRegular.lean`, `SmallCases.lean`, `OneJump.lean`, `RootSystems.lean`, `SingleFromTwo.lean`, `ZeroOnAllLevels.lean`, `Continuum.lean`, `NoZeroOnAllLevels.lean`, `TangentFunctional.lean`, `FiniteRankVariations.lean`, `OrbitalEquations.lean`, `OrbitalEquationsGiveGround.lean`, `PotentialRegular.lean`, `PotentialUnique.lean` and `RealMatricesSuffice.lean`. The other files there are steps of these proofs |
| `MolecularGround/Analysis/` | Analytical lemmas for Coulomb Hamiltonians, density regularity, localization, spectral estimates, and closed forms. Includes the estimates and analytic continuation arguments used in the positivity and inversion proofs |
| `Challenge.lean` | The nine statements and their definitions in one Mathlib-only file |
| `Solution.lean` | Imports or declares all nine Comparator theorems and checks their axiom dependencies |
| `comparator.json` | The single Comparator configuration for `Challenge.lean` and `Solution.lean` |
| `formalization.yaml` | The description of the project for the Palomar registry of Lean proofs |
| `AXIOMS.md` | The axioms that the main theorems use |
| `MANIFEST.sha256` | The SHA-256 of every other file of this folder. `sha256sum -c MANIFEST.sha256` checks them |
| `scripts/check_axioms.lean` | Imports the audited Solution and reports the axiom dependencies of all nine targets |
| `scripts/check_definitions.lean` | Checks numbers in the definitions on examples: exponents, derivatives of series, binomial coefficients |
| `scripts/check_hydrogen.lean` | Checks the removal of an electron on two explicit states of one electron and one nucleus: energies, rates of decay and the zero at the nucleus |
| `scripts/check_removal.lean` | Applies the removal of electrons to the ground states of a molecule with any number of electrons, once, twice, and until no electron is left |

The other files hold definitions for the statements and the lemmas that are proved.

## Comparator targets

| Fixed-integer targets | Fractional-mean targets |
| --- | --- |
| `MolecularGround.exists_ground_state` | `MolecularGround.Fractional.physicalRealMeanAttainment` |
| `MolecularGround.ground_states_finite` | `MolecularGround.Fractional.physicalRealMeanRepresentation` |
| `MolecularGround.ground_states_decay` | `MolecularGround.Fractional.sharpUniformTrimerClass` |
| `MolecularGround.ground_density_representation` | `MolecularGround.Fractional.physicalRealMeanOfStrictCount` |
| | `MolecularGround.Fractional.physicalRealMeanPlateau` |

## Build

Run from this directory with [elan](https://github.com/leanprover/elan) installed. The versions
of Lean and Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes `Solution.lean`, which checks the axiom dependencies of all nine
targets. The following optional commands report those dependencies and check selected definitions
and examples.

```sh
lake env lean scripts/check_axioms.lean
lake env lean scripts/check_definitions.lean
lake env lean scripts/check_hydrogen.lean
lake env lean scripts/check_removal.lean
```

## Independent verification

To reproduce the secure verification, use a clean checkout on a compatible Linux host with
Bubblewrap sandbox support. From this directory, run:

```sh
lake exe cache get
lake build
lake comparator --paranoid
```

The nine-target independent clean-source run passed on 29 December 2026 with Lean 4.36.0
(Linux arm64) and the built-in Bubblewrap sandbox. All six kernels (Lean paranoid,
lean4lean, nanoda, con-leche, con-ron and Lean default) accepted the solution; exit code 0.
The exact verified source revision was `b106f2fffcc794b996808827602f7bcb78d462a5`.
The verification transcript has SHA-256 `a289c1790fba742b389a82dfebc351d2992a08d948af37079e0c12ae4ec05994`.
The Lean proofs, theorem statements, Comparator configuration, and toolchain pins are unchanged in this release.
