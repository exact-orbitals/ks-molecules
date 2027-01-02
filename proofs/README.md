# The written proof

These pages prove the [four integer-sector statements](../STATEMENT.md#the-four-strictly-bound-statements). The separate [positive regular density theorem](../STATEMENT.md#positive-regular-densities-theorem-2-of-the-integer-preprint) is proved by [kinetic energy](kinetic-energy.md), [orbital equations](orbital-equations.md), [potential regularity](potential-regular.md), and [potential uniqueness](potential-unique.md). For the paper’s exposition, see the [integer preprint](https://hexagonmath.org/2701.01021v1). These pages follow the Lean proof in [`lean/`](../lean/README.md). The integer proof pages end with tables of the Lean files that they describe.

## The fractional-mean extension

The five [fractional-mean statements](../STATEMENT.md#electron-numbers-specified-by-their-mean) have a separate proof beginning with [fractional-mean.md](fractional-mean.md). It reuses the fixed-sector estimates below. The supporting pages give the detailed derivations in the order they are needed.

| Page | Content |
| --- | --- |
| [fractional-expanded-means.md](fractional-expanded-means.md) | Strict-count criterion, above-neutral extension and plateau attainment |
| [fractional-attainment-inverse.md](fractional-attainment-inverse.md) | Strict binding and compactness, regularity at total density, and the real-trace inverse and uniqueness |
| [fractional-fock.md](fractional-fock.md) | The energy and kinetic trace identities for normal Fock states, including the original competing vectors |
| [fractional-trimer-estimates.md](fractional-trimer-estimates.md) | Physical ground selection, tagged-fiber matching, transverse zero and bridge energy |
| [fractional-trimer.md](fractional-trimer.md) | Uniform ground-mixture exposure, positive odd carrier and the logarithmic annulus obstruction |
| [fractional-potential-classes.md](fractional-potential-classes.md) | The global Kato and Lieb inclusions in the absolute infinitesimal class |

The class obstruction is for the selected trimer mixture and ground one-body density-matrix representation. The normal stationary Fock representation at real mean is the separate existence and uniqueness result, valid under the strict-count condition. On the plateau only the energy infimum and threshold-state attainment are determined.

## Relation to prior work

The following comparison places the [four integer-sector statements](../STATEMENT.md#the-four-strictly-bound-statements) in the context of earlier work, including the related results cited in the integer preprint.

### Background

- W. Kohn and L. J. Sham, “Self-Consistent Equations Including Exchange and Correlation Effects” (1965), [doi:10.1103/PhysRev.140.A1133](https://doi.org/10.1103/PhysRev.140.A1133).
- J. P. Perdew, R. G. Parr, M. Levy, and J. L. Balduz, Jr., “Density-Functional Theory for Fractional Particle Number: Derivative Discontinuities of the Energy” (1982), [doi:10.1103/PhysRevLett.49.1691](https://doi.org/10.1103/PhysRevLett.49.1691).
- W. Kohn, “v-Representability and Density Functional Theory” (1983), [doi:10.1103/PhysRevLett.51.1596](https://doi.org/10.1103/PhysRevLett.51.1596).
- E. H. Lieb, “Density functionals for Coulomb systems” (1983), [doi:10.1002/qua.560240302](https://doi.org/10.1002/qua.560240302).
- S. Fournais, M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof and T. Østergaard Sørensen, “The electron density is smooth away from the nuclei” (2002), [doi:10.1007/s002200200668](https://doi.org/10.1007/s002200200668).
- P. Deift, W. Hunziker, B. Simon and E. Vock, “Pointwise bounds on eigenfunctions and wave packets in N-body quantum systems IV” (1978), [doi:10.1007/BF01940758](https://doi.org/10.1007/BF01940758).

### Closest results

| Source | What it proves or states | Compared with the four statements |
| --- | --- | --- |
| S. Fournais, M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof and T. Østergaard Sørensen, “Positivity of the spherically averaged atomic one-electron density” (2008), [doi:10.1007/s00209-007-0215-3](https://doi.org/10.1007/s00209-007-0215-3), preprint [math-ph/0608022](https://arxiv.org/abs/math-ph/0608022) | For the ground state of an atom, the average of the density over each sphere about the nucleus is positive | Statement 4 has the density itself, at every point, for every strictly bound molecule |
| É. Cancès, T. Duez, J. van Gog, A. B. Lauritsen, M. Lewin, J. Oldenburg and J. Toulouse, “Variational and geometric time-dependent density-functional theory of electronic systems” (2026, preprint), [arXiv:2611.21431](https://arxiv.org/abs/2611.21431), p. 19 and Appendix B | The ground-state density of a neutral molecule is conjectured to be positive everywhere, and “the validity of this conjecture seems unknown at present”. A model of spin-polarized electrons with a smooth interaction that is not repulsive has a density that vanishes on a line | Statement 4 proves positivity for every molecule below its ionization threshold. For neutral molecules the strict drop follows from the binding argument in [fractional-attainment-inverse.md](fractional-attainment-inverse.md#which-integer-sectors-can-appear), which proves the relevant Zhislin range $`n<Z+1`$. The model is not a molecule |
| A. B. Lauritsen, M. Lewin and J. Oldenburg, “The inverse problem of time-dependent density functional theory on the torus” (2026, preprint), [arXiv:2609.08984](https://arxiv.org/abs/2609.08984), Section 2 | The question which densities come from a ground state was recently solved in one dimension, and “the case of higher dimensions is largely open” | Statement 4 answers it for the ground densities of strictly bound molecules |
| OpenAI, “A Coulomb ground-state density without Kohn–Sham ensemble representation” (2026, preprint), [github.com/openai/math](https://github.com/openai/math/tree/main/preprints/A-Coulomb-Ground-State-Density-without-Kohn-Sham-Ensemble-Representation-September-25-2026), Theorem 1.1 | The ground density of one molecule with three electrons has no Kohn–Sham potential in $`L^{3/2}+L^\infty`$ | The class $`\mathcal C_2`$ is larger. With it statement 4 applies to every strictly bound molecule |
| C. Haycraft, “A Kohn–Sham Hamiltonian for the OpenAI three-electron density: a note on representability beyond $`L^{3/2}+L^\infty`$” (2026, preprint), [doi:10.2139/ssrn.7607180](https://doi.org/10.2139/ssrn.7607180), Theorem 3.7 | A Kohn–Sham operator for that one density | One density |
| FormalChem Collaboration and K. Hu, “Quantitative Hohenberg–Kohn inversion for three-dimensional Coulomb systems: an essential-spectrum theory of pure-state $`v`$-representability” (version 2, December 24, 2026, preprint), [aiXiv:2612.09705](https://aixiv.online/abs/2612.09705), Theorems 8B, 11A and 11B (statements read, proofs not checked) | On a fixed torus: every density in $`W^{2,p}`$, $`2<p<3`$, with a positive minimum has a unique potential, at each positive temperature and at temperature zero. In the whole space: a description of all densities of strictly bound ground states for one electron, and for two electrons of opposite spin that do not interact. For more electrons in the whole space: potentials that vary inside a bounded domain, and the density there, which is assumed to be positive | Statement 4 proves that the ground density of a molecule is positive, and it gives a potential in the whole space for any number of electrons |
| J. Oldenburg, “The inverse potential in Coulomb ground-state density functional theory” (2026, preprint), [Hexagon 2612.03834v1](https://hexagonmath.org/2612.03834v1) | An interacting Coulomb ground density has an admissible Kohn–Sham ensemble potential precisely when it is positive everywhere; the remainder is locally Lipschitz and the potential analytic away from the nuclei | The positivity proof supplies the hypothesis for every strictly bound molecule. The complementary orbital construction proves ground-state minimization and uniqueness in the closable class, without requiring a separately finite potential integral against the density |
| J. Chen and M. J. Stott, “v-representability for systems of a few fermions” (1991), [doi:10.1103/PhysRevA.44.2809](https://doi.org/10.1103/PhysRevA.44.2809) | Ensembles for spherical densities of a few fermions, not at the level of a mathematical proof (abstract read) | Every strictly bound molecule, without symmetry |
| L. Garrigue, “Building Kohn–Sham potentials for ground and excited states” (2022), [doi:10.1007/s00205-022-01804-1](https://doi.org/10.1007/s00205-022-01804-1), Corollary 3.6 | Potentials whose densities approximate a given density | An exact potential |
| P. E. Lammert, “In search of the Hohenberg–Kohn theorem” (2018), [doi:10.1063/1.5034215](https://doi.org/10.1063/1.5034215); T. Carvalho Corso, “A maximal Hohenberg–Kohn theorem for non-interacting systems via potential theory” (2026, preprint), [arXiv:2607.12852](https://arxiv.org/abs/2607.12852) | Uniqueness of the potential in the Kato class, and among form-bounded distributions on a domain | Uniqueness in $`\mathcal C_2`$, which has potentials that are not form-bounded |

Statements 1, 2 and 3 are known. The Lean project proves them again from Mathlib. The remaining physical positivity condition in Oldenburg’s inverse theorem is established here for every strictly bound molecule. Our orbital-based inverse proof is a complementary construction giving the ground-state occupation and uniqueness in the stated closable class.

## Proof outline

| Page | Contents |
| --- | --- |
| [ground-states.md](ground-states.md) | Statements 1 to 3: a ground state exists, the ground states span a space of finite dimension, and they decay exponentially at one rate |
| [density-regular.md](density-regular.md) | The density of a ground state is Lipschitz, and smooth off the nuclei. A zero of the density is a zero of the wave function |
| [escape.md](escape.md) | From every localized eigenvector some electrons leave in a cone of directions at the full exponential rate, and the others stay |
| [two-estimates.md](two-estimates.md) | Two estimates with a weight close to this rate |
| [ion-at-infinity.md](ion-at-infinity.md) | The electrons that stay are left in a localized eigenvector, and a zero stays |
| [small-cases.md](small-cases.md) | No zero for one or two electrons, and none at the nucleus of an atom |
| [one-electron.md](one-electron.md) | The levels of one electron below zero, the decay of its eigenfunctions, and the inverse of $`h-L`$ off the eigenfunctions |
| [staying-electrons.md](staying-electrons.md) | If at most two electrons stay, their localized solutions have one common weight, and there is an estimate off these solutions |
| [expansion.md](expansion.md) | The expansion of the wave function in a cone of directions in which electrons leave |
| [zero-expansion.md](zero-expansion.md) | If this expansion is zero, the wave function decays faster in the cone |
| [shell-bound.md](shell-bound.md) | A bound for an eigenvector at its full exponential rate |
| [continuation.md](continuation.md) | An eigenvector with this rate continues to complex scales of all electrons but one |
| [complete-escape.md](complete-escape.md) | The electrons never leave all together |
| [formal-solutions.md](formal-solutions.md) | The series that describes the electrons that leave last, and its construction if one electron stays |
| [second-removal.md](second-removal.md) | The construction of such a series if two electrons stay |
| [root-systems.md](root-systems.md) | A formal solution near a complex root of the distance: an equation for the last electron |
| [one-jump.md](one-jump.md) | A solution of this equation at one level gives one at every other level |
| [all-levels.md](all-levels.md) | A zero of the last electron passes to all its levels |
| [contours.md](contours.md) | The operator of one electron on a complex contour of the radius |
| [continuum.md](continuum.md) | What functions show at no level they do not show at all, and no level is at or above zero |
| [nuclei.md](nuclei.md) | No nucleus is off the origin if the zero passes to all levels |
| [positivity.md](positivity.md) | How these parts show that the density has no zero |
| [kinetic-energy.md](kinetic-energy.md) | The least kinetic energy of a density is attained, and a linear functional is below it |
| [orbital-equations.md](orbital-equations.md) | The orbitals of the minimizer satisfy the equations of a potential |
| [potential-regular.md](potential-regular.md) | This potential is bounded relative to the attraction of the nuclei and smooth off the nuclei |
| [potential-unique.md](potential-unique.md) | The potential represents the density, and it is unique up to a constant |

## Notation

**The molecule.** The nuclei are finitely many distinct points $`R_a\in\mathbb R^3`$ with charges $`Z_a>0`$. There is at least one. Their attraction is $`V(y)=\sum_aZ_a/|y-R_a|`$. A configuration of $`n`$ electrons is $`x=(x_1,\dots,x_n)`$ with $`x_i\in\mathbb R^3`$. The Coulomb energy and the operator are
```math
W(x)=-\sum_iV(x_i)+\sum_{i<j}\frac1{|x_i-x_j|},\qquad H_n=-\tfrac12\Delta+W .
```
For $`n=0`$ the operator $`H_0`$ is zero.

**Wave functions** $`\Psi=(\Psi_\sigma)_\sigma`$ have one component for each choice $`\sigma`$ of the $`n`$ spins, and $`H_n`$ acts on each component. Norms and integrals of $`|\Psi|^2`$ contain the sum over $`\sigma`$. A *state* is an antisymmetric wave function in $`H^1`$, and $`E_n`$ is the infimum of its energy $`\mathcal E`$ over the states with norm one. A *ground state* is a state with norm one and the energy $`E_n`$.

**A localized eigenvector** of $`H_n`$ with the energy $`E`$ is an antisymmetric $`\Psi\ne0`$ in $`H^1`$ that solves $`H_n\Psi=E\Psi`$ in the sense of distributions and satisfies $`e^{b|x|}\Psi\in L^2`$ for some $`b>0`$. By statement 3 every ground state below the ionization threshold is one.

**Zeros.** $`\Psi`$ *vanishes at* $`p\in\mathbb R^3`$ if for every electron $`j`$
```math
\int_{|x_j-p|<t}|\Psi|^2=o(t^3)\qquad(t\to0).
```
This does not depend on the choice of $`\Psi`$ on a null set.

**Hardy's inequality** is $`\int|f|^2/|y-R|^2\,dy\le4\int|\nabla f|^2\,dy`$ for $`f\in H^1(\mathbb R^3)`$. It is used in the position of one electron, also with another electron in place of the nucleus $`R`$. It gives
```math
\int|W|\,|\Psi|^2\le\varepsilon\int|\nabla\Psi|^2+C_\varepsilon\int|\Psi|^2,\qquad \int|W|^2|\Psi|^2\le C\int|\nabla\Psi|^2 ,
```
for every $`\varepsilon>0`$. The first bound is meant by *form bounded with bound zero*. By the second bound $`\Delta\Psi\in L^2`$ for a localized eigenvector, so $`\Psi\in H^2`$.

$`C`$ and $`c`$ are positive constants that may change from line to line.
