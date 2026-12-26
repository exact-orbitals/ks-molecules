# Every Strictly Bound Molecule Has a Kohn–Sham Potential

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25658345.svg)](https://doi.org/10.5281/zenodo.25658345)

[Statement](STATEMENT.md) · [Scope and Lean theorems](SCOPE.md) · [Written proof](proofs/README.md) · [Challenge.lean](lean/Challenge.lean) · [Build](lean/README.md) · [Relation to prior work](proofs/README.md#relation-to-prior-work)

Kohn–Sham theory replaces the interacting electrons of a molecule with noninteracting electrons that have the same density. The replacement is exact only if some potential gives them this density. We prove that every molecule below its ionization threshold has such a potential. The nuclei are finitely many fixed points with any positive charges, the electrons have spin and repel one another with the full Coulomb interaction, and the ground-state energy of the $`N`$ electrons is below that of $`N-1`$. The density of every ground state, pure or mixed, is then continuous and positive at every point, and some potential has a ground state of $`N`$ noninteracting electrons, in general mixed, with this density and finite kinetic energy. This potential is smooth off the nuclei, it differs from the attraction of the nuclei by a locally bounded function, and among the locally integrable potentials whose energy form is bounded below and closable it is the only one with such a ground state, up to a constant. The whole proof is checked in Lean.

## Why a density might have no potential

For one electron the density $`\rho`$ gives the potential by a formula, $`v-e=\Delta\sqrt\rho/(2\sqrt\rho)`$, where $`e`$ is the energy of the orbital. The formula divides by the density, so it fails where the density is zero. For more electrons there is no such formula, but zeros are again the danger. So the main part of the proof shows that the density of a molecule has no zero.

The class of potentials matters too. The density of one molecule with three electrons has no potential in $`L^{3/2}+L^\infty`$, the class in which the interacting problem is usually posed ([proof](https://github.com/openai/math/tree/main/preprints/A-Coulomb-Ground-State-Density-without-Kohn-Sham-Ensemble-Representation-September-25-2026)). The class here is larger. It asks only for what gives the noninteracting electrons an energy operator: the energy form on smooth functions with compact support is bounded below and closable.

## The idea of the proof

**No zeros.** Suppose the density is zero at a point $`p`$. Then a ground state vanishes when any of its electrons is at $`p`$. Far from the molecule some electrons leave in a cone of directions, and the electrons that stay are left in a bound state of their own, which still vanishes at $`p`$. This is repeated until one electron is left in the field of the nuclei. For one electron the zero passes from one energy level to all levels at once, and then to all functions, which is impossible.

**The potential.** Among all noninteracting states with a given density one has the least kinetic energy, and this least energy is a convex function of the density. At a density without zeros this function has a tangent, and the tangent is given by a potential. The orbitals of the state with the least kinetic energy satisfy the equations of this potential, and these equations give its regularity. That the potential is unique is a form of the Hohenberg–Kohn theorem.

The [written proof](proofs/README.md) has every step. It follows the Lean proof, and each page ends with a table of the Lean files that it describes.

## The proof is checked in Lean

All four statements of [STATEMENT.md](STATEMENT.md) are proved in Lean 4 from the three standard axioms of its mathematical library, Mathlib. A reader who trusts Lean and these axioms needs to check only that the definitions and statements in Lean say what the text says. One file, [Challenge.lean](lean/Challenge.lean), holds them without the proofs, and [SCOPE.md](SCOPE.md) sets each claim beside its Lean theorem.

With [elan](https://github.com/leanprover/elan) installed, these commands check the proof:

```sh
cd lean
lake exe cache get
lake build
```

The build fails if a main theorem depends on any axiom beyond these three. On Linux with `bubblewrap` installed, `lake comparator` also checks that the project proves exactly the statements in `Challenge.lean`.

## Use of AI

The written proof and its Lean formalization were generated entirely by AI models, using a multi-agent discovery system developed by the author. The author set the goal and the standard of proof, directed the work, and decided which results are claimed. AI models that did not write a part reviewed it. There has been no peer review.

## Contents

| Path | Content |
| --- | --- |
| [STATEMENT.md](STATEMENT.md) | The setting and the four statements |
| [SCOPE.md](SCOPE.md) | Each claim, its Lean theorem, and what is not claimed |
| [proofs/](proofs/README.md) | The written proof, opening with its relation to prior work; one page for each part |
| [lean/](lean/README.md) | The Lean project, with build steps |
| [CHANGELOG.md](CHANGELOG.md) | What each release adds, changes, or withdraws |

Questions, comments, and critical feedback are welcome: [victor.amin@ncis.org](mailto:victor.amin@ncis.org). To report an error, please open an issue with the error-report form. Corrections appear in new releases, each archived on Zenodo with its own DOI.

## License

This repository is licensed under [Apache-2.0](LICENSE).
