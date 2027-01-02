# Lean

[STATEMENT.md](../STATEMENT.md) states the four strictly-bound molecular, one positive-regular-density and five fractional-mean
results. [SCOPE.md](../SCOPE.md) maps the statements to the Lean definitions and theorems.

`Challenge.lean` imports only Mathlib and contains all ten theorem statements. It uses one
deliberate `sorry` for each theorem so that the Comparator can check the statements against
the proofs in `Solution.lean`.

| File | Content |
| --- | --- |
| `MolecularGround/SevenDefinitions.lean` | The shared definitions for the integer and fractional theorems. It imports only Mathlib; the weak Laplacian and regular density predicates are in `MolecularGround/Statements/Density.lean` |
| `MolecularGround/MainDefinitions.lean` | Re-exports the shared definitions for existing imports |
| `MolecularGround/PositiveRegularDensityRepresentation.lean` | The positive-regular-density inverse theorem and real/complex equivalence |
| `MolecularGround/MainTheorems.lean` | `exists_ground_state`, `ground_states_finite`, `ground_states_decay` and `ground_density_representation` |
| `MolecularGround/Fractional/` | The real-mean attainment, stationary Fock representation, trimer, strict-count and plateau proofs |
| `MolecularGround/Statements/` | The statements that the parts of the proof give each other |
| `MolecularGround/Joins/` | Proofs that join these statements |
| `MolecularGround/Proofs/` | Proofs of statements from `Statements/`: `WeightedIdentity.lean`, `EscapeExists.lean`, `SlowVariation.lean`, `StayingEstimate.lean`, `LocalCompactness.lean`, `IonAtInfinity.lean`, `FastContinuation.lean`, `Binding.lean`, `HalfPlane.lean`, `DensityRegular.lean`, `SmallCases.lean`, `OneJump.lean`, `RootSystems.lean`, `SingleFromTwo.lean`, `ZeroOnAllLevels.lean`, `Continuum.lean`, `NoZeroOnAllLevels.lean`, `TangentFunctional.lean`, `FiniteRankVariations.lean`, `OrbitalEquations.lean`, `OrbitalEquationsGiveGround.lean`, `PotentialRegular.lean`, `PotentialUnique.lean` and `RealMatricesSuffice.lean`. The other files there are steps of these proofs |
| `MolecularGround/Analysis/` | Analytical lemmas for Coulomb Hamiltonians, density regularity, localization, spectral estimates, and closed forms. Includes the estimates and analytic continuation arguments used in the positivity and inversion proofs |
| `Challenge.lean` | The ten statements and their definitions in one Mathlib-only file |
| `Solution.lean` | Imports or declares all ten Comparator theorems and checks their axiom dependencies |
| `comparator.json` | The single Comparator configuration for `Challenge.lean` and `Solution.lean` |
| `formalization.yaml` | The description of the project for the Palomar registry of Lean proofs |
| `AXIOMS.md` | The axioms that the main theorems use |
| `MANIFEST.sha256` | The SHA-256 of every other file of this folder. `sha256sum -c MANIFEST.sha256` checks them |
| `scripts/check_axioms.lean` | Imports the audited Solution and reports the axiom dependencies of all ten targets |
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
| `MolecularGround.positive_regular_density_representation` | `MolecularGround.Fractional.physicalRealMeanPlateau` |

## Build

Run from this directory with [elan](https://github.com/leanprover/elan) installed. The versions
of Lean and Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes `Solution.lean`, which checks the axiom dependencies of all ten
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
Bubblewrap sandbox support and the official Comparator available in the pinned Lean toolchain. From this directory, run:

```sh
lake exe cache get
lake build
lake comparator --paranoid
```

The ten-target v2.1 clean-source official Comparator ran from 02:44:29 to 04:17:14 UTC on 2 January 2027 with Lean 4.36.0 on Linux x86_64, using standard Bubblewrap isolation. All ten statements matched, all ten axiom checks passed, and all six kernels (Lean paranoid, lean4lean, nanoda, con-leche, con-ron, and Lean default) accepted; exit code 0. See the [v2.1 verification record](../VERIFICATION.md) for the exact input hashes and documentation-only refresh.

The independent nine-target predecessor v2.0 passed on 29 December 2026 with Lean 4.36.0 on Linux arm64 and standard Bubblewrap isolation (verified source revision `b106f2fffcc794b996808827602f7bcb78d462a5`; transcript SHA-256 `a289c1790fba742b389a82dfebc351d2992a08d948af37079e0c12ae4ec05994`).
