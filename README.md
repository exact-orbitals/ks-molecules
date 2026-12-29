# Kohn–Sham Potentials for Molecules with Integer and Fractional Electron Numbers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25658345.svg)](https://doi.org/10.5281/zenodo.25658345)

[Statements](STATEMENT.md) · [Scope and Lean theorems](SCOPE.md) · [Written proofs](proofs/README.md) · [Fractional proof](proofs/fractional-mean.md) · [Lean challenge](lean/Challenge.lean) · [Build](lean/README.md)

Kohn–Sham theory replaces the interacting electrons of a molecule with noninteracting electrons that have the same density. The replacement is exact only if some potential gives them this density. We prove existence and uniqueness of this potential for two classes of molecular ground states: every strictly bound molecule with a fixed integer number of electrons, and molecules with a prescribed positive mean electron number whenever strict binding holds at an integer count at or above the mean. This includes every positive mean up to the total nuclear charge, and extends to bound negative ions. Where there is no such strict drop, we determine the energy infimum and characterize its attainment.

The second result is new in version 2.0. It does not assume that the mean is an integer or that the interacting ground state is a mixture of adjacent electron numbers. It also shows why the class of potentials in the first result cannot generally be made smaller. At large equilateral separations of H₃, adding any sufficiently small positive fraction of a particular two-electron ground state to a three-electron ground state produces a ground density whose exact Kohn–Sham potential belongs to none of three commonly used smaller classes.

## What is a fractional electron number?

A system never contains a fraction of an electron in a number measurement. An ensemble can, however, contain states with different integer electron numbers. Its mean electron number and its density are the corresponding weighted averages. For example, mixing neutral H₃ with H₃⁺ with weights $1-t$ and $t$ gives a mean of $3-t$ electrons.

The ground energy at a given mean is the infimum of the ensemble energies. It equals the lower convex envelope of the integer ground energies. Whether an ensemble attains this infimum is a separate question. Whenever some integer count at or above the mean is strictly bound, our fractional-electron theorem proves that the infimum is attained and that every occupied nonvacuum sector of a minimizing ensemble is strictly bound. This includes every positive mean up to the total nuclear charge; above neutrality the binding hypothesis matters. It does not rely on an assumption that successive integer energies are convex.

## The results

**Integer electron numbers.** If removal of one electron costs energy, the density of every molecular ground state, pure or mixed, is continuous and positive at every point. It is exactly the density of a noninteracting ground ensemble with the same number of electrons and finite kinetic energy. The potential is unique up to an additive constant among the locally integrable potentials whose energy form is bounded below and closable.

**Fractional mean electron numbers.** Whenever some integer count at or above a positive mean is strictly bound, the interacting minimum is attained. Every minimizing ensemble occupies only finitely many number sectors, and each occupied nonempty sector is strictly bound. Every spin-summed density of a minimizing ensemble has a continuous, everywhere positive representative. It is the density of an exact noninteracting ground ensemble at the same mean. This ensemble can be realized by one stationary mixture of Slater determinants; its occupied orbitals satisfy the equations of the potential, and its kinetic energy is finite. The scalar potential is unique up to a constant in the same closable class.

**The plateau.** Adding an electron at infinity cannot raise the ground-energy infimum. If there is no strict drop at or above the mean, the integer energies have reached their minimum, and the fixed-mean infimum equals it. An ensemble of the specified mean attains it exactly when an actual ground state exists at some integer count at or above the mean. Every attaining ensemble gives positive weight to some count at or above the mean that is at the ionization threshold ($E_n=E_{n-1}$) and has an actual ground state. The theorem does not assert existence or a Kohn–Sham representation for such threshold states.

In the two representation results the potential is smooth away from the nuclei and differs from their Coulomb attraction by a locally bounded function. The nuclei are fixed, with positive real charges, and the electrons have spin and repel one another through the full Coulomb interaction.

## Why the class of potentials matters

For one electron the density $\rho$ gives the potential, up to a constant, by the formula $v-e=\Delta\sqrt\rho/(2\sqrt\rho)$. It divides by a function that becomes very small far from the molecule. The same difficulty appears, in a different form, for many electrons.

The class used here asks only for what gives the noninteracting electrons an energy operator: the energy form on smooth functions with compact support must be bounded below and closable. In the first version this class allowed us to represent every strictly bound molecular ground density.

The fractional result establishes a stronger limitation. At every sufficiently large equilateral separation of the three protons, there is a selected pair of actual ground states: a real, mirror-even neutral ground state with spin projection $1/2$, and an ionic singlet. For every sufficiently small positive admixture of the ion, their mixture attains the ground energy at mean $3-t$. No scalar potential in the Lieb class, the global Kato class, or the class of potentials whose absolute value is infinitesimally form-bounded relative to the kinetic energy can reproduce its density through a minimizing one-body density matrix at that mean. The existence theorem still supplies a potential in the closable class. This need for a broader class of potentials arises from a physical ground density, not from an approximate inversion or an artificially prescribed density.

The theorem concerns a specified family of mixtures; it does not say that every fractional-electron density requires the larger class.

## The idea of the proof

**No zeros.** If the density of a strictly bound molecule is zero at a point, the ground state vanishes when any of its electrons is at that point. Electrons can be removed in a cone of directions, with the electrons that stay retaining the zero. Repeating this reaches a contradiction for one electron.

**The potential.** Among noninteracting states with a given density one has the least kinetic energy. At a positive density the variation of this energy produces a potential, whose orbital equations give its regularity. At a real mean electron number, the resulting one-body state can also be realized as a single stationary determinant ensemble. The proof of the fractional result first establishes attainment and binding of the interacting ensemble, so the integer positivity theorem can be applied to its occupied nonvacuum number sectors. A strictly bound count at or above the prescribed mean guarantees a negative supporting slope in the convex envelope; when the slope has reached the plateau, an actual threshold eigenstate is instead required for attainment.

**The smaller classes.** The trimer result follows the different decay channels of the neutral and ionic states far from the nuclei. Even a small ion weight produces a family of regions in which any representing potential violates the stronger global form bounds. This is a separate conclusion from local positivity and existence.

The [written proof](proofs/README.md) contains the original integer argument and the [real-mean proof](proofs/fractional-mean.md), with supporting proofs. See [STATEMENT.md](STATEMENT.md) and [SCOPE.md](SCOPE.md) for the precise fractional statements and their formal counterparts.

## Lean formalization

All nine theorem statements are proved in Lean 4 using only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`. [Challenge.lean](lean/Challenge.lean) contains their statements and definitions and imports only Mathlib. The build checks the proofs and their axiom dependencies. A reader who trusts Lean and these axioms can focus on checking that `Challenge.lean` matches the written statements. In an independent clean-source build, all nine targets passed `lake comparator --paranoid`, which checks the proofs against `Challenge.lean` using Lean's kernel and five additional verification checks.

[SCOPE.md](SCOPE.md) sets each claim beside its Lean theorem and identifies the supporting lemmas. With [elan](https://github.com/leanprover/elan) installed, run from the release directory:

```sh
cd lean
lake exe cache get && lake build
```

See the [Lean build and verification instructions](lean/README.md) for details.

## Use of AI

The written proof and its Lean formalization were generated entirely by AI models, using a multi-agent discovery system developed by the author. The author set the goal and the standard of proof, directed the work, and decided which results are claimed. Other AI models independently reviewed the mathematical proofs and compared the written statements with the Lean theorems. The results are being prepared for publication in research manuscripts intended for peer review.

## Contents

| Path | Content |
| --- | --- |
| [STATEMENT.md](STATEMENT.md) | The setting and the integer and fractional statements |
| [SCOPE.md](SCOPE.md) | Each claim, its Lean counterpart, and what is not claimed |
| [proofs/](proofs/README.md) | Written proofs of the original and real-mean statements, and relation to prior work |
| [lean/](lean/README.md) | The Lean project, with build steps |
| [CHANGELOG.md](CHANGELOG.md) | What each release adds, changes, or withdraws |

Questions, comments, and critical feedback are welcome: [victor.amin@ncis.org](mailto:victor.amin@ncis.org). To report an error, please open an issue with the error-report form. Corrections appear in new releases, each archived on Zenodo with its own DOI.

## License

This repository is licensed under [Apache-2.0](LICENSE).
