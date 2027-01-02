# Kohn–Sham Potentials for Molecules with Integer and Fractional Electron Numbers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25658345.svg)](https://doi.org/10.5281/zenodo.25658345)

[Statements](STATEMENT.md) · [Scope and Lean theorems](SCOPE.md) · [Written proofs](proofs/README.md) · [Fractional proof](proofs/fractional-mean.md) · [Lean challenge](lean/Challenge.lean) · [Build](lean/README.md) · [Verification](VERIFICATION.md)

**Preprint (integer electron numbers):** [Strictly bound Coulomb molecules have positive densities and Kohn–Sham potentials](https://hexagonmath.org/2701.01021v1), Victor Amin (2027). [PDF](https://hexagonmath.org/pdf/2701.01021v1).

Kohn–Sham theory replaces the interacting electrons of a molecule with noninteracting electrons with the same density. The replacement is exact only if a local potential gives them this density. We prove that such a potential exists for every strictly bound Coulomb molecule with fixed nuclei, including every neutral molecule and positive ion. The spin-summed ground-state density is continuous and positive everywhere, and the potential is unique up to a constant in a class larger than the usual Lieb class.

![A molecule with two nuclei and five interacting electrons, its everywhere-positive ground-state density, and the common scalar potential for five noninteracting electrons with that density.](figures/fig1-theorem.png)

*Figure 1 of the integer preprint (schematic).* The density has nuclear cusps but no zeros. The representing potential retains the bare nuclear attraction at each nucleus, with a locally bounded remainder, and is smooth elsewhere.

## The results

**Integer electron numbers.** If removal of one electron costs energy, the density of every molecular ground state, pure or mixed, is continuous and positive at every point. It is exactly the density of a noninteracting ground ensemble with the same number of electrons and finite kinetic energy. The potential is unique up to an additive constant among the locally integrable potentials whose energy form is bounded below and closable.

**Positive regular densities.** Positivity and local regularity suffice for an exact scalar potential, whether or not the density comes from an interacting ground state. For an everywhere-positive, locally Lipschitz density of positive integer mass $`N`$ with $`\sqrt{\rho}\in H^1`$, smooth off the nuclei and with a locally integrable distributional Laplacian $`g`$ such that $`g+4V\rho`$ is locally essentially bounded ($`V=\sum_a Z_a/|x-R_a|`$), the potential has the same local regularity and uniqueness as above (Theorem 2 of the preprint).

**Fractional mean electron numbers.** A system never contains a fraction of an electron in a number measurement. An ensemble can, however, contain states with different integer electron numbers. Its mean electron number and its density are the corresponding weighted averages. For example, mixing neutral H₃ with H₃⁺ with weights $`1-t`$ and $`t`$ gives a mean of $`3-t`$ electrons. The ground energy at that mean is the lower convex envelope of the integer ground energies.

Whenever some integer count at or above a positive mean is strictly bound, the interacting minimum is attained. Every minimizing ensemble occupies only finitely many number sectors, and each occupied nonvacuum sector is strictly bound. This includes every positive mean up to the total nuclear charge; above neutrality the binding hypothesis matters. Every spin-summed density of a minimizing ensemble has a continuous, everywhere positive representative. It is the density of an exact noninteracting ground ensemble at the same mean. This ensemble can be realized by one stationary mixture of Slater determinants; its occupied orbitals satisfy the equations of the potential, and its kinetic energy is finite. The scalar potential is unique up to a constant in the same closable class. The fractional manuscript is in preparation; the written results and formalization are included here.

**The plateau.** Adding an electron at infinity cannot raise the ground-energy infimum. If there is no strict drop at or above the mean, the integer energies have reached their minimum, and the fixed-mean infimum equals it. An ensemble of the specified mean attains it exactly when an actual ground state exists at some integer count at or above the mean. Every attaining ensemble gives positive weight to some count at or above the mean that is at the ionization threshold ($`E_n=E_{n-1}`$) and has an actual ground state. The theorem does not assert existence or a Kohn–Sham representation for such threshold states.

In all three representation results the potential is smooth away from the nuclei and differs from their Coulomb attraction by a locally bounded function. In the interacting problems, the nuclei are fixed, with positive real charges, and the electrons have spin and repel one another through the full Coulomb interaction.

## Why the class of potentials matters

For one electron the density $`\rho`$ gives the potential, up to a constant, by the formula $`v-\varepsilon=\Delta\sqrt{\rho}/(2\sqrt{\rho})`$. It divides by a function that becomes very small far from the molecule. The same difficulty appears, in a different form, for many electrons.

The class used here asks only for what gives the noninteracting electrons an energy operator: the energy form on smooth functions with compact support must be bounded below and closable. For fixed integer electron numbers, this class suffices to represent every strictly bound molecular ground density.

The fractional result establishes a stronger limitation. For three protons in an equilateral triangle at sufficiently large separation, there is a selected pair of actual ground states: a real, mirror-even neutral ground state with spin projection $`1/2`$, and an ionic singlet. For every sufficiently small positive admixture of the ion, their mixture attains the ground energy at mean $`3-t`$. No scalar potential in the Lieb class, the global Kato class, or the class of potentials whose absolute value is infinitesimally form-bounded relative to the kinetic energy can reproduce its density through a minimizing one-body density matrix at that mean. The existence theorem still supplies a potential in the closable class. This need for a broader class of potentials arises from a physical ground density, not from an approximate inversion or an artificially prescribed density.

The theorem concerns a specified family of mixtures; it does not say that every fractional-electron density requires the larger class.

## The idea of the proof

**No zeros.** If the density of a strictly bound molecule had a zero, following the spatial far-field decay of its wavefunction would lead through a sequence of localized ionic states, each retaining that zero. For the last electron, the accumulation of Coulomb levels at zero energy carries the zero to the continuum. The nuclear field forces vanishing to every order, leading to a contradiction.

**The potential.** Among noninteracting states with a given density one has the least kinetic energy. At a positive regular density, relative density variations yield a common local potential, its orbital equations, and a ground-state spectral inequality. The orbital equations also give the decomposition of the potential into the nuclear attraction and a locally bounded remainder. This construction is independent of the positivity proof (Theorem 2 of the integer preprint). At a real mean electron number, the resulting one-body state can also be realized as a single stationary determinant ensemble. The proof of the fractional result first establishes attainment and binding of the interacting ensemble, so the integer positivity theorem can be applied to its occupied nonvacuum number sectors. A strictly bound count at or above the prescribed mean guarantees a negative supporting slope in the convex envelope; when the slope has reached the plateau, an actual threshold eigenstate is instead required for attainment.

**The smaller classes.** The trimer result follows the different decay channels of the neutral and ionic states far from the nuclei. Even a small ion weight produces a family of regions in which any representing potential violates the stronger global form bounds. This is a separate conclusion from local positivity and existence.

The [written proof](proofs/README.md) contains the original integer argument and the [real-mean proof](proofs/fractional-mean.md), with supporting proofs. See [STATEMENT.md](STATEMENT.md) and [SCOPE.md](SCOPE.md) for the precise fractional statements and their formal counterparts.

## Lean formalization

Version 2.1 adds a separate formal theorem for the positive-regular-density representation result (Theorem 2 of the integer preprint) while preserving the nine previously verified targets. [Challenge.lean](lean/Challenge.lean) contains all ten statements and definitions and imports only Mathlib. The ten targets depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. In an uninterrupted, independent clean-source Linux build, `lake comparator --paranoid` matched all ten statements and all six kernels accepted the solution. See the [verification record](VERIFICATION.md). A reader who trusts Lean and these axioms can focus on whether `Challenge.lean` matches the mathematical statements. The integer preprint originally cited the [v2.0 archive](https://doi.org/10.5281/zenodo.25739870); this release supplies the additional standalone target.

[SCOPE.md](SCOPE.md) sets each claim beside its Lean theorem and identifies the supporting lemmas. With [elan](https://github.com/leanprover/elan) installed, run from the release directory:

```sh
cd lean
lake exe cache get && lake build
```

See the [Lean build and verification instructions](lean/README.md) for details.

## Use of AI

The written proof and its Lean formalization were generated entirely by AI models, using a multi-agent discovery system developed by the author. The author chose the research questions and standard of proof, directed the work, and edited and assessed the manuscript. The author has personally reviewed the integer Challenge definitions and statements, including the additional v2.1 target, and confirms their correspondence to the physical model and formally verified claims. The clean-source kernel verification is described in [VERIFICATION.md](VERIFICATION.md). See the integer preprint for the detailed contribution statement. The author takes full responsibility for its content.

## Contents

| Path | Content |
| --- | --- |
| [STATEMENT.md](STATEMENT.md) | The setting and the integer and fractional statements |
| [SCOPE.md](SCOPE.md) | Each claim, its Lean counterpart, and what is not claimed |
| [proofs/](proofs/README.md) | Written proofs of the original and real-mean statements, and relation to prior work |
| [lean/](lean/README.md) | The Lean project, with build steps |
| [CHANGELOG.md](CHANGELOG.md) | What each release adds, changes, or withdraws |
| [VERIFICATION.md](VERIFICATION.md) | Exact ten-target verification scope and reproducibility |

Questions, comments, and critical feedback are welcome: [victor.amin@ncis.org](mailto:victor.amin@ncis.org). To report an error, please open an issue with the error-report form. Corrections appear in new releases, each archived on Zenodo with its own DOI.

## License

This repository is licensed under [Apache-2.0](LICENSE).
