# The equations of the orbitals

Let $`\rho`$, $`T`$ and $`\ell`$ be as in [kinetic-energy.md](kinetic-energy.md), and let $`\gamma=\sum_in_i|\varphi_i\rangle\langle\varphi_i|`$ be a density matrix with the density $`\rho`$ and the least kinetic energy $`T`$. Let $`F`$ be the set of the $`i`$ with $`n_i=2`$. It is finite.

> **Theorem.** Let $`\Delta\rho+4V\rho`$ be bounded on compact sets. After a rotation of the orbitals $`\varphi_i`$, $`i\in F`$, there are numbers $`\varepsilon_i\le\mu`$ for the occupied orbitals, with $`\varepsilon_i=\mu`$ for $`i\notin F`$, such that the function
> ```math
> v=\frac1\rho\Big(\tfrac14\Delta\rho-\tau+e\Big),\qquad \tau=\tfrac12\sum_in_i|\nabla\varphi_i|^2,\qquad e=\sum_in_i\varepsilon_i\varphi_i^2
> ```
> has the following properties. It is locally integrable and bounded above on every compact set. For all bounded $`a\in H^1`$ with compact support
> ```math
> \tfrac12\int\nabla a\cdot\nabla\varphi_i+\int v\,a\,\varphi_i=\varepsilon_i\int a\,\varphi_i ,
> \tag{1}
> ```
> ```math
> \tfrac12\int|\nabla a|^2+\int v\,a^2\ge\mu\int a^2+\sum_{i\in F}(\varepsilon_i-\mu)\Big(\int a\,\varphi_i\Big)^2 .
> \tag{2}
> ```

The rotation of the orbitals with occupation two does not change $`\gamma`$.

## 1. Changes of finite rank

**Lemma.** *Let $`\mathcal D\subset L^2(\mathbb R^3)`$ be a linear space that contains the occupied orbitals of a density matrix $`\gamma`$, and let $`q`$ be a symmetric bilinear form on $`\mathcal D`$. Suppose that $`\sum_kq(a_k,b_k)\ge0`$ for every change $`\sum_k(|a_k\rangle\langle b_k|+|b_k\rangle\langle a_k|)`$ of finite rank with $`a_k,b_k\in\mathcal D`$ that keeps the trace and the bounds $`0\le\gamma\le2`$. Then, after a rotation of the orbitals with occupation two, there are numbers $`\varepsilon_i\le\mu`$ for the occupied orbitals, with $`\varepsilon_i=\mu`$ for $`i\notin F`$, such that for all $`a\in\mathcal D`$ the following holds.*
```math
q(a,\varphi_i)=\varepsilon_i\langle a,\varphi_i\rangle,\qquad
q(a,a)\ge\mu\|a\|^2+\sum_{i\in F}(\varepsilon_i-\mu)\langle a,\varphi_i\rangle^2 .
\tag{3}
```

*Proof.* The occupations below two are at most some $`n_*<2`$, since their sum is finite. Let $`\varphi`$ be an occupied orbital, and let $`a\in\mathcal D`$ be orthogonal to all orbitals with occupation two. Consider the change
```math
t\,\big(|a\rangle\langle\varphi|+|\varphi\rangle\langle a|\big)+s\,\big(|a\rangle\langle a|-\|a\|^2|\varphi\rangle\langle\varphi|\big),\qquad s\ge0 .
```
It keeps the trace if $`t=0`$ or $`a\perp\varphi`$. It keeps the bounds if $`s`$ and $`t^2/s`$ are small: the lower bound because the occupation of $`\varphi`$ is positive, and the upper bound because $`\gamma\le n_*`$ on the vectors orthogonal to the orbitals with occupation two. So
```math
2t\,q(a,\varphi)+s\,\big(q(a,a)-\|a\|^2q(\varphi,\varphi)\big)\ge0 .
```
With $`s=Kt^2`$, $`K`$ large and $`t\to0`$ from both sides this gives $`q(a,\varphi)=0`$ if $`a\perp\varphi`$. With $`t=0`$ it gives $`q(\varphi,\varphi)\|a\|^2\le q(a,a)`$.

Rotate the orbitals with occupation two so that $`q`$ is diagonal on them, and put $`\varepsilon_i=q(\varphi_i,\varphi_i)`$. Every $`a\in\mathcal D`$ is a combination of the orbitals in $`F`$, of $`\varphi_i`$ and of a vector that is orthogonal to all of them. So the equation in (3) follows from what is shown. The inequality for $`a=\varphi_j`$, $`j\notin F`$, gives $`\varepsilon_i\le\varepsilon_j`$ for all occupied $`i`$. So all $`\varepsilon_j`$ with $`j\notin F`$ have the same value $`\mu`$. If there are none, let $`\mu=\max\varepsilon_i`$. In both cases $`\mu`$ belongs to an occupied orbital. Write $`a=\sum_{i\in F}\langle a,\varphi_i\rangle\varphi_i+a'`$. Then $`q(a',a')\ge\mu\|a'\|^2`$, and the lower bound follows. $`\square`$

**The form.** Let $`\mathcal D`$ be the space of all functions in $`H^1`$ that are bounded by a multiple of $`\sqrt\rho`$. It contains the occupied orbitals, since $`n_i\varphi_i^2\le\rho`$. For $`a,b\in\mathcal D`$ the function $`ab/\rho`$ is a variation. Put
```math
q(a,b)=\tfrac12\int\nabla a\cdot\nabla b-\ell(ab/\rho) .
```
A change of $`\gamma`$ as in the lemma gives a density matrix with the density $`\rho(1+u)`$, $`u=2\sum_ka_kb_k/\rho`$, and the kinetic energy $`T+\sum_k\int\nabla a_k\cdot\nabla b_k`$. Its orbitals are in $`H^1`$: with the embedding $`J`$ of $`H^1`$ in $`L^2`$ the new matrix is $`J\Theta J^*`$ with a trace class operator $`\Theta`$ on $`H^1`$, and $`J\Theta J^*f=\nu f`$ gives $`f=J(\nu^{-1}\Theta J^*f)`$. The kinetic energy is a trace with $`\Theta`$, so it does not depend on how the matrix is written as a sum. By the theorem on the tangent functional $`T+\ell(u)`$ is at most the new kinetic energy, so $`\sum_kq(a_k,b_k)\ge0`$. Hence (3) holds for $`q`$.

## 2. The kinetic energy and the orbital energies

*Claim:* $`T\le\sum_in_i\varepsilon_i=\int e`$.

If all occupations are zero or two, let $`S=F`$ and $`m=0`$. Otherwise fix $`j`$ with $`0<n_j<2`$, and let $`S`$ be a finite set that contains $`F`$ and $`j`$. Remove the orbitals outside $`S`$ from $`\gamma`$ and add their occupation $`m=\sum_{i\notin S}n_i`$ to $`n_j`$. For large $`S`$ this is a density matrix. Its density is $`\rho(1+u)`$ with $`1+u=\big(\sum_{i\in S}n_i\varphi_i^2+m\varphi_j^2\big)/\rho`$. By $`\ell(1)=0`$ and the equations $`\frac12\int|\nabla\varphi_i|^2-\ell(\varphi_i^2/\rho)=\varepsilon_i`$ the inequality of the tangent functional becomes
```math
T\le\sum_{i\in S}n_i\varepsilon_i+m\,\varepsilon_j .
```
Let $`S`$ grow. Then $`m\to0`$, and the claim follows.

## 3. The functional as an integral

Let $`U=(\sqrt{n_i}\varphi_i)_i`$, so $`|U|^2=\rho`$, $`\frac12|\nabla U|^2=\tau`$ and $`\langle\nabla U,U\rangle=\frac12\nabla\rho`$.

**An upper bound.** For every variation $`\theta`$
```math
\ell(\theta^2)\le\int\theta^2(\tau-e)+\tfrac12\int\theta\,\nabla\theta\cdot\nabla\rho .
\tag{4}
```
*Proof.* The equation (3) for $`a=\theta^2\varphi_i`$ gives $`\ell(\theta^2\varphi_i^2/\rho)`$ as an integral. The sum over a finite set $`S`$ of orbitals is the part of the right side of (4) that belongs to them. For the rest let $`t=(\sum_{i\notin S}n_i\varphi_i^2)^{1/2}`$ and $`\psi=\theta t`$. This function is in $`\mathcal D`$, and by (3) $`q`$ is bounded below by a number $`-c`$ times the square of the norm, so
```math
\ell(\psi^2/\rho)=\tfrac12\int|\nabla\psi|^2-q(\psi,\psi)\le\tfrac12\int|\nabla\psi|^2+c\int\psi^2 .
```
We have $`|\nabla t|^2\le\sum_{i\notin S}n_i|\nabla\varphi_i|^2`$ and $`|\nabla\psi|\le|\theta||\nabla t|+|\nabla\theta|\,t`$. As $`S`$ grows, both integrals tend to zero, the one with $`|\nabla\theta|^2t^2\le|\nabla\theta|^2\rho`$ by dominated convergence. $`\square`$

**Equality.** Take $`\theta=1+zu`$ with a variation $`u`$ and a real number $`z`$. The left side of (4) is $`2z\,\ell(u)+z^2\ell(u^2)`$. The right side is a polynomial in $`z`$ whose value at $`z=0`$ is $`T-\int e\le0`$, by section 2. So this value is zero, and the terms of first order agree:
```math
\ell(u)=\int u\,(\tau-e)+\tfrac14\int\nabla u\cdot\nabla\rho .
\tag{5}
```

## 4. The potential

Let $`u`$ have compact support. An integration by parts in (5) gives $`\ell(u)=-\int v\rho u`$ with the function $`v`$ of the theorem. Every bounded $`a\in H^1`$ with compact support is in $`\mathcal D`$, since $`\rho`$ is continuous and positive. For such $`a`$ and $`u=a\varphi_i/\rho`$ or $`u=a^2/\rho`$ the statements (3) are (1) and (2).

On a compact set $`\rho`$ is at least a positive number, $`\Delta\rho\le C-4V\rho\le C`$, $`\tau\ge0`$ and $`e\le\mu\rho`$. So $`v`$ is bounded above there. It is locally integrable, because $`V`$, $`\tau`$ and $`e`$ are. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/FiniteRank`, `FormChange`, `KineticChange`, `EnergyForm`, `Proofs/FiniteRankVariations`, `OrbitalForm` |
| §2 | `Proofs/OrbitalEnergySum` |
| §3 | `Proofs/OrbitalTail`, `OrbitalFunctional` |
| §4 | `Proofs/OrbitalEquations` |

The statements are `FiniteRankVariations` and `OrbitalEquationsExist` in `Statements/Potential.lean`, and the theorem is `orbitalEquationsExist`.
