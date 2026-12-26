# One or two electrons, and the nucleus of an atom

The notation is that of the [overview](README.md#notation).

> **Proposition.** Let $`E_N<E_{N-1}`$, and let $`\Psi`$ be a ground state of $`N\ge1`$ electrons.
>
> 1. If $`N\le2`$, then $`\Psi`$ vanishes at no point.
> 2. If the molecule has only one nucleus, then $`\Psi`$ does not vanish at this nucleus.

For a state $`s`$ let $`q(s)=\mathcal E(s)-E_N\|s\|^2`$, and let $`q(s,t)`$ be the real symmetric form with $`q(s,s)=q(s)`$. It is not negative on states, so $`q(s,t)^2\le q(s)\,q(t)`$. For the ground state $`q(\Psi)=0`$, hence $`q(\Psi,t)=0`$ for every state $`t`$.

## 1. A kernel

For $`z\in\mathbb R^3`$ and $`\epsilon>0`$ let
```math
K_\epsilon(z)=\frac{\epsilon^2}{|z|\,(|z|^2+\epsilon^2)^2}.
```

**Lemma 1.** *Let $`\mu`$ be a finite measure on $`\mathbb R^3`$ with $`\mu(|z|<t)=o(t^3)`$ for $`t\to0`$. Then $`\int K_\epsilon\,d\mu\to0`$ for $`\epsilon\to0`$.*

*Proof.* Let $`\delta>0`$, and let $`\mu(|z|<t)\le\delta t^3`$ for $`t\le t_0`$. In particular the point zero has no mass. Divide the ball of radius $`t_0/2`$ into the shells $`2^k\epsilon\le|z|<2^{k+1}\epsilon`$, $`k\in\mathbb Z`$. On a shell with $`k<0`$ the kernel is at most $`2^{-k}\epsilon^{-3}`$ and the measure at most $`8\delta\,2^{3k}\epsilon^3`$. On a shell with $`k\ge0`$ the kernel is at most $`2^{-5k}\epsilon^{-3}`$. The sum over all shells is at most $`C\delta`$. Outside the ball the kernel is at most $`\epsilon^2(t_0/2)^{-5}`$. $`\square`$

## 2. The nucleus of an atom

Let the only nucleus have the charge $`Z`$ and the position $`p`$, and suppose that $`\Psi`$ vanishes at $`p`$. Put $`y_j=x_j-p`$.

**A shift costs little energy.** For $`a\in\mathbb R^3`$ let $`\Psi_a(x)=\Psi(x_1+a,\dots,x_N+a)`$. The shift changes only the attraction, so
```math
q(\Psi_a)=Z\sum_\sigma\int\sum_j\Big(\frac1{|y_j|}-\frac1{|y_j-a|}\Big)|\Psi_\sigma|^2 .
\tag{1}
```
Add this over the six vectors $`a=\pm re_i`$, where $`e_1,e_2,e_3`$ is the standard basis. For $`|y|\le2r`$ the sum of the brackets is at most $`6/|y|`$. For $`|y|>2r`$ the function $`1/|y-a|`$ is smooth for $`|a|\le r`$, the terms of odd order cancel, the terms of second order cancel because $`1/|y|`$ is harmonic, and the rest is at most $`Cr^4|y|^{-5}`$. In both cases
```math
\sum_a\Big(\frac1{|y|}-\frac1{|y-a|}\Big)\le C\,r^2K_r(y).
```
By Lemma 1 the sum of the six energies $`q(\Psi_a)`$ is $`o(r^2)`$. None of them is negative, so each of them is $`o(r^2)`$.

**The total force is zero.** Let $`m`$ be a bounded smooth function of $`x`$ with bounded gradient, symmetric in the electrons and zero if some $`|y_j|<2\delta`$. Then $`m\Psi`$ is a state. Let $`(m\Psi)_a`$ be its shift. The energies $`q((m\Psi)_a)`$ have a common bound, so $`q(\Psi_a,(m\Psi)_a)^2\le C\,q(\Psi_a)=o(r^2)`$ for $`|a|=r`$. Since $`q(\Psi,m\Psi)=0`$, the change of the attraction gives
```math
q(\Psi_a,(m\Psi)_a)=Z\sum_\sigma\int m\sum_j\Big(\frac1{|y_j|}-\frac1{|y_j-a|}\Big)|\Psi_\sigma|^2 .
```
Take $`a=re_i`$, divide by $`r`$ and let $`r\to0`$. By dominated convergence
```math
\sum_\sigma\int m\,F_i\,|\Psi_\sigma|^2=0,\qquad F(x)=\sum_j\frac{y_j}{|y_j|^3}.
```
Let $`\chi\ge0`$ be a smooth symmetric cutoff that is zero if an electron is close to $`p`$ and if $`|x|`$ is large, and take $`m=\chi F_i`$. Then $`\chi F_i^2|\Psi|^2=0`$ almost everywhere, for $`i=1,2,3`$ and all such $`\chi`$. So $`F=0`$ almost everywhere where $`\Psi\ne0`$.

But $`F\ne0`$ almost everywhere. For given positions of the other electrons $`F=0`$ prescribes the value of $`y_1/|y_1|^3`$, and the map $`z\mapsto z/|z|^3`$ is injective. So $`\Psi=0`$, a contradiction.

## 3. A zero spreads

Let $`X`$ be the position of electron $`j`$ and $`y`$ the positions of the others.

**Lemma 2.** *Let $`w\ge0`$ be in $`L^2`$ and solve $`H_Nw=Ew`$ in the sense of distributions. Let $`T`$ be the set $`|X-p|<R`$, $`|y-y_0|<\varrho`$, and let the Coulomb energy be bounded from above on $`T`$. If the integral of $`w^2`$ over $`|X-p|<t`$ is $`o(t^3)`$, then $`w=0`$ almost everywhere on $`T`$.*

*Proof.* Let $`\theta(u)=e^{-1/u}`$ for $`u>0`$ and $`\theta(u)=0`$ for $`u\le0`$. The function $`b(y)=\theta(\varrho^2-|y-y_0|^2)`$ is positive exactly for $`|y-y_0|<\varrho`$ and satisfies $`\Delta b\ge-C_2b`$, since near the boundary the second derivative of $`\theta`$ dominates. For $`\epsilon>0`$ let
```math
g_\epsilon(X)=\frac1s\,\theta\Big(\frac{R-s}\tau\Big),\qquad s=\sqrt{\epsilon^2+|X-p|^2}.
```
This is $`h(s)/s`$ with $`h(s)=\theta((R-s)/\tau)`$. In three dimensions
```math
\Delta g_\epsilon=\Big(1-\frac{\epsilon^2}{s^2}\Big)\frac{h''}s+\frac{3\epsilon^2h'}{s^4}-\frac{3\epsilon^2h}{s^5}.
```
From $`\theta''(u)=(1-2u)u^{-4}\theta(u)`$ it follows that $`h''\ge Ah`$ for every given $`A`$, if $`\tau`$ is large. So
```math
\Delta g_\epsilon\ge A\,g_\epsilon-C\,K_\epsilon(X-p)\,1_{|X-p|<R},
```
with $`C`$ independent of $`\epsilon`$. The product $`\varphi_\epsilon=g_\epsilon b`$ is a smooth function with compact support. On $`T`$ let $`W-E\le C_1`$, and choose $`A=2(C_1+1)+C_2`$. Then
```math
(H_N-E)\varphi_\epsilon\le-\varphi_\epsilon+C\,K_\epsilon(X-p)\,1_T .
```
Multiply by $`w\ge0`$ and integrate. The left side gives zero, so $`\int\varphi_\epsilon w\le C\int_TK_\epsilon(X-p)\,w`$. By the Cauchy–Schwarz inequality the integral of $`w`$ over the part $`|X-p|<t`$ of $`T`$ is at most $`(Ct^3)^{1/2}\,o(t^3)^{1/2}=o(t^3)`$. By Lemma 1 the right side tends to zero for $`\epsilon\to0`$. The function $`\varphi_\epsilon`$ increases as $`\epsilon`$ decreases. So $`\int\varphi_\epsilon w=0`$ for every $`\epsilon>0`$. Every point of $`T`$ has $`\varphi_\epsilon>0`$ for small $`\epsilon`$. $`\square`$

## 4. One or two electrons

For one and for two electrons there is a function $`\chi\ne0`$ of the spins that changes by the sign of a permutation of the electrons: the constant one, and the singlet. Let
```math
w=\Big(\sum_\sigma|\Psi_\sigma|^2\Big)^{1/2}
```
be the length of the ground state.

**The length solves the equation.** The function $`w`$ is symmetric, and $`|\nabla w|^2\le\sum_\sigma|\nabla\Psi_\sigma|^2`$ by the Cauchy–Schwarz inequality. So $`\chi w`$ is a state, and its energy divided by the square of its norm is at most $`E_N`$. Hence $`q(\chi w)=0`$ and $`q(\chi w,t)=0`$ for all states $`t`$. Take $`t=\chi\eta`$ with a symmetric test function $`\eta`$. As $`w`$ is symmetric, the equation $`H_Nw=E_Nw`$ then holds against all test functions.

**No zero.** Suppose that $`\Psi`$ vanishes at $`p`$. Then the integral of $`w^2`$ over $`|x_j-p|<t`$ is $`o(t^3)`$ for every $`j`$. For almost every $`z=(z_1,\dots,z_N)`$ the distances $`|z_j-p|`$ are different. Let electron $`j`$ be the closest to $`p`$. Take $`R`$ slightly larger than $`|z_j-p|`$ and $`\varrho`$ small. On the set $`T`$ of Lemma 2 for $`y_0=(z_k)_{k\ne j}`$ the electrons then have distances from each other above a positive number. So the repulsion is bounded on $`T`$, and the attraction is negative. By Lemma 2 $`w=0`$ near $`z`$. So $`w=0`$ almost everywhere, a contradiction. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/MassNearSet` |
| §2 | `Analysis/StateShift`, `SixPoints`, `UnitField`, `Proofs/AtomNucleus` |
| §3 | `Analysis/Pole`, `ZeroSpreads` |
| §4 | `Analysis/StateLength`, `Proofs/FewElectrons`, `SmallCases` |

The theorem is `noZeroInSmallCases` in `Proofs/SmallCases.lean`.
