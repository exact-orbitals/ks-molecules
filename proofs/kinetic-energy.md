# The least kinetic energy of a density

This page and the next three go from a density to its potential. They do not mention the interacting electrons. On this page $`\rho`$ is a continuous positive function on $`\mathbb R^3`$ with integral $`N\ge1`$ and $`\sqrt\rho\in H^1`$.

A *density matrix* of $`N`$ electrons is $`\gamma=\sum_in_i|\varphi_i\rangle\langle\varphi_i|`$ with orthonormal functions $`\varphi_i\in L^2(\mathbb R^3)`$, the *orbitals*, and occupations $`0\le n_i\le2`$ with sum $`N`$. Its density is $`\sum_in_i\varphi_i^2`$, and its kinetic energy is $`\frac12\sum_in_i\int|\nabla\varphi_i|^2`$. An orbital is *occupied* if $`n_i\ne0`$. All functions are real here. Section 6 of [potential-unique.md](potential-unique.md) treats complex orbitals.

A *variation* of $`\rho`$ is a bounded function $`u`$ with a weak gradient and $`\int\rho|\nabla u|^2<\infty`$. Its size is $`\|u\|=\|u\|_\infty+(\int\rho|\nabla u|^2)^{1/2}`$.

> **Theorem.** The least kinetic energy $`T`$ of all density matrices with the density $`\rho`$ is finite and attained. There is a linear functional $`\ell`$ on the variations with $`\ell(1)=0`$, $`|\ell(u)|\le C\|u\|`$ and
> ```math
> T'\ge T+\ell(u)
> ```
> for every variation $`u\ge-1`$ with $`\int\rho u=0`$ and every density matrix with the density $`\rho(1+u)`$ and the kinetic energy $`T'`$.

## 1. Factors

Let $`U`$ be a function on $`\mathbb R^3`$ with values in a Hilbert space $`H`$ and
```math
\Big\|\int\kappa\,U\Big\|^2\le2\int\kappa^2\qquad(\kappa\in L^2(\mathbb R^3)).
\tag{1}
```
It is a *factor* with the density $`|U|^2`$ and the kinetic energy $`\frac12\int|\nabla U|^2`$.

- *From $`\gamma`$ to a factor.* $`U=(\sqrt{n_i}\,\varphi_i)_i`$ is a factor with the density and the kinetic energy of $`\gamma`$. After a rotation of $`H`$ it is the kernel $`U(x)(y)`$ of the square root of $`\gamma`$, with $`H=L^2(\mathbb R^3)`$. This kernel is symmetric in $`x`$ and $`y`$.
- *From a factor to $`\gamma`$.* The Gram operator $`h\mapsto\int\langle U,h\rangle U`$ on $`H`$ is compact and symmetric. Let $`b_i`$ be an orthonormal basis of eigenvectors. The functions $`\langle b_i,U\rangle`$ are orthogonal in $`L^2(\mathbb R^3)`$, and by (1) the squares of their norms are at most two. After normalization they are the orbitals of a density matrix with the density $`|U|^2`$. Its trace is $`\int|U|^2`$, and its kinetic energy is that of $`U`$.
- *Convex combinations.* For factors $`U`$, $`U'`$ and $`0\le\lambda\le1`$ the pair $`(\sqrt\lambda\,U,\sqrt{1-\lambda}\,U')`$ is a factor. Its density and its kinetic energy are the convex combinations.

## 2. The least kinetic energy is attained

Let $`U_k`$ be symmetric factors with the density $`\rho`$ whose kinetic energies tend to the infimum. A subsequence converges weakly in $`H^1`$ to some $`U`$. For $`p\in L^2(\mathbb R^3)`$ the functions $`\langle U_k,p\rangle`$ are bounded in $`H^1`$ and at most $`\|p\|\sqrt\rho`$. So they converge in $`L^2`$, by [local compactness](ground-states.md#2-local-compactness). By the symmetry of the kernels the vector $`\int p\,U_k`$ of $`L^2(\mathbb R^3)`$ is this function $`\langle U_k,p\rangle`$. So $`\int p\,U_k`$ converges in norm.

Hence the averages of $`U_k`$ over small balls converge in norm at every point. As in the proof of local compactness they differ from $`U_k`$ little, uniformly in $`k`$, and $`|U_k|^2=\rho`$ controls what is far away. So $`U_k\to U`$ in $`L^2`$. Therefore $`|U|^2=\rho`$ and (1) holds for $`U`$, and the kinetic energy of $`U`$ is at most the infimum. Section 3 with $`u=0`$ shows that the infimum is finite.

## 3. Densities close to $`\rho`$

**Lemma.** *There is $`B`$ such that for every variation $`u`$ with $`\|u\|\le\frac12`$ and $`\int\rho u=0`$ some density matrix has the density $`\rho(1+u)`$ and a kinetic energy of at most $`B`$.*

*Proof.* The function $`f=\sqrt{1+u}\,\sqrt\rho`$ is in $`H^1`$ with a bound that does not depend on $`u`$, and $`f^2=\rho(1+u)`$. For wave vectors $`k_1,\dots,k_K`$ consider the $`2K`$ functions
```math
a_p\in\big\{K^{-1/2}\cos(k_j\cdot x),\ K^{-1/2}\sin(k_j\cdot x)\big\},\qquad\sum_pa_p^2=1 .
```
The matrix $`\int\rho\,a_pa_{p'}`$ has diagonal elements of at most $`N/K`$. By the lemma of Riemann and Lebesgue its other elements are as small as we like, if the vectors $`k_j`$, their sums and their differences are long. So for large $`K`$ and suitable $`k_j`$ this matrix is at most one. Then the matrix $`\int f^2a_pa_{p'}`$ is at most $`\frac32`$, since $`1+u\le\frac32`$. So $`U=(a_pf)_p`$ satisfies (1). Its density is $`f^2`$, and $`|\nabla U|^2=|\nabla f|^2+f^2\sum_p|\nabla a_p|^2`$. $`\square`$

## 4. The linear functional

For a variation $`u`$ let $`Pu=u-\frac1N\int\rho u`$, so that $`\rho(1+Pu)`$ has the integral $`N`$. Let $`\mathcal F(u)`$ be the set of the kinetic energies of the density matrices with the density $`\rho(1+Pu)`$. By section 1 these sets are convex in $`u`$: if $`T_1\in\mathcal F(u_1)`$ and $`T_2\in\mathcal F(u_2)`$, then some element of $`\mathcal F(\lambda u_1+(1-\lambda)u_2)`$ is at most $`\lambda T_1+(1-\lambda)T_2`$. The least element of $`\mathcal F(0)`$ is $`T`$, and by section 3 every variation $`u`$ of small size has an element of $`\mathcal F(u)`$ below $`B`$. By the extension theorem of M. Riesz a linear functional $`\ell`$ satisfies
```math
T'\ge T+\ell(u)\qquad\text{for all }u\text{ and }T'\in\mathcal F(u).
```
For constants $`c`$ we have $`\mathcal F(c)=\mathcal F(0)`$, so $`c\,\ell(1)\le0`$ for all $`c`$ and $`\ell(1)=0`$. For small $`\|u\|`$ we have $`\ell(\pm u)\le B-T`$, so $`|\ell(u)|\le C\|u\|`$. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/Factors`, `KineticChange` |
| §2 | `Analysis/LeastKinetic` |
| §3 | `Analysis/RelativeVariations`, `SpreadFrames`, `NearbyDensities` |
| §4 | `Analysis/Subgradient`, `Proofs/TangentFunctional` |

The statement is `TangentFunctional` in `Statements/Potential.lean`, and the theorem is `tangentFunctional`.
