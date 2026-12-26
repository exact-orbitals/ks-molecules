# Lean

This project proves that every strictly bound molecule has a Kohn–Sham potential. A molecule is strictly bound if its lowest energy with N electrons is below that with N - 1. Then it has a ground state, the ground states span a space of finite dimension, and they decay exponentially at one rate. The density of every ground state, pure or mixed, is continuous and positive at every point. Some potential has a ground state of N noninteracting electrons, in general mixed, with this density and finite kinetic energy. The potentials are the real, locally integrable functions whose energy form is bounded below and closable, and only one of them has such a ground state, up to a constant.

The main theorems take no hypothesis except the physical ones. No module of the proof declares an axiom or contains a `sorry`. `Challenge.lean` has four deliberate `sorry`, one in place of the proof of each main theorem, for the comparison of the statements.

| File | Content |
| --- | --- |
| `MolecularGround/MainDefinitions.lean` | Every definition that the main theorems use. It imports only Mathlib |
| `MolecularGround/MainTheorems.lean` | `exists_ground_state`, `ground_states_finite`, `ground_states_decay` and `ground_density_representation` |
| `MolecularGround/Statements/` | The statements that the parts of the proof give each other |
| `MolecularGround/Joins/` | Proofs that join these statements |
| `MolecularGround/Proofs/` | Proofs of statements from `Statements/`: `WeightedIdentity.lean`, `EscapeExists.lean`, `SlowVariation.lean`, `StayingEstimate.lean`, `LocalCompactness.lean`, `IonAtInfinity.lean`, `FastContinuation.lean`, `Binding.lean`, `HalfPlane.lean`, `DensityRegular.lean`, `SmallCases.lean`, `OneJump.lean`, `RootSystems.lean`, `SingleFromTwo.lean`, `ZeroOnAllLevels.lean`, `Continuum.lean`, `NoZeroOnAllLevels.lean`, `TangentFunctional.lean`, `FiniteRankVariations.lean`, `OrbitalEquations.lean`, `OrbitalEquationsGiveGround.lean`, `PotentialRegular.lean`, `PotentialUnique.lean` and `RealMatricesSuffice.lean`. The other files there are steps of these proofs |
| `MolecularGround/Analysis/` | General lemmas: smoothing in `H¹` and `H²`, product rules, Hardy's inequality, weights and their derivatives, exchange of electrons, averages over some electrons, limits of solutions, states with some electrons held fixed, nearly optimal states, states moved as a whole, test functions with a pole, densities of one electron, derivatives along a common shift of all electrons, density matrices as functions with values in a Hilbert space, variations of a density, changes of finite rank, density matrices with real and with complex orbitals, closed forms of potentials and their local parts, cutoffs `cos θ`, ground states with the same density, functions that are locally in `H¹`, bounded gradients, derivatives of all orders from an equation, the equation of the unit vectors of all orbitals, difference quotients, one electron in spaces with an exponential weight, formal series in powers of `s` and `log s` and their transforms of all orders, moments of eigenfunctions against `e^(-κ|y|)` near a nucleus and their leading coefficients, a map from ℝ⁴ that makes eigenfunctions analytic at a nucleus, complex reflections of a line, the resolvent of one electron on contours in the complex plane and its continuation to a second sheet, double series in the distances of two electrons and their logarithms, a curve in the complex plane for every coordinate with the equation, the Coulomb energy and the weights on it |
| `Challenge.lean` | The definitions and the four main theorems as statements without proofs. It imports only Mathlib, so it is enough to read this file to know what the project is to prove |
| `Solution.lean` | Imports the proofs, and fails unless each main theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound` |
| `comparator.json` | The input of `lake comparator`, which compares the theorems of `Solution.lean` with those of `Challenge.lean` |
| `formalization.yaml` | The description of the project for the Palomar registry of Lean proofs |
| `AXIOMS.md` | The axioms that the main theorems use |
| `MANIFEST.sha256` | The SHA-256 of every other file of this folder. `sha256sum -c MANIFEST.sha256` checks them |
| `scripts/check_axioms.lean` | Checks that the main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound` |
| `scripts/check_definitions.lean` | Checks numbers in the definitions on examples: exponents, derivatives of series, binomial coefficients |
| `scripts/check_hydrogen.lean` | Checks the removal of an electron on two explicit states of one electron and one nucleus: energies, rates of decay and the zero at the nucleus |
| `scripts/check_removal.lean` | Applies the removal of electrons to the ground states of a molecule with any number of electrons, once, twice, and until no electron is left |

The other files hold definitions for the statements and the lemmas that are proved.

**Build.** The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
lake env lean scripts/check_definitions.lean
lake env lean scripts/check_hydrogen.lean
lake env lean scripts/check_removal.lean
```

**Compare the statements.** On Linux, with `bubblewrap` installed and the packages in place, `lake comparator` checks that the project proves exactly the statements of `Challenge.lean`.
