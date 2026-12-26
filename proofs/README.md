# The written proof

These pages prove the statements of [STATEMENT.md](../STATEMENT.md). They follow the Lean proof in [`lean/`](../lean/README.md). Each page ends with a table of the Lean files that it describes.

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
