# From one level to all levels

A [formal solution](formal-solutions.md) at one level of one electron gives eigenfunctions that are zero at the origin. This page shows that this zero passes to every level: it stays under all chains of derivatives and projections to levels. The proof uses the [equation at a root](root-systems.md) and [one jump](one-jump.md). The notation is that of the [overview](README.md#notation).

## Statement

Let $`h=-\frac12\Delta-V`$. For $`b<0`$ let $`W_b`$ be the [space of eigenfunctions](one-electron.md#statement) and $`P_b`$ the projection of $`L^2`$ to $`W_b`$. If $`b`$ is no level, $`P_b=0`$. For $`\zeta\in\mathbb C^3`$ write $`\zeta\cdot y=\sum_a\zeta_ay_a`$ and $`\partial_\zeta=\zeta\cdot\nabla`$.

**Words.** The *words* of a function $`A_0\in W_b`$ are $`A_0`$ itself and all functions
```math
 P_{b_n}\partial_\zeta\,P_{b_{n-1}}\partial_\zeta\cdots P_{b_1}\partial_\zeta A_0,\qquad b_1,\dots,b_n<0 .
```
The derivatives are weak ones, because an eigenfunction has a kink at each nucleus.

**Symmetries.** A *symmetry* for $`\zeta`$ is a linear map $`S`$ on functions that maps every $`W_b`$ to itself with $`(Su)(0)=u(0)`$, and with
```math
 S\,P_{b'}(\zeta\cdot y)^ku=P_{b'}(\zeta\cdot y)^kSu\qquad\text{for }u\in W_b,\ b,b'<0,\ k\ge0 .
```
The identity is one.

> **Theorem.** Let there be a group solution or a single solution at the level $`b`$. There is a nonempty open set $`\mathcal O\subset\mathbb R^3`$ such that for every $`n\in\mathcal O`$ there are orthonormal vectors $`e,f`$ orthogonal to $`n`$ and a function $`A\in W_b`$ with $`A\ne0`$ and $`A(0)=0`$ that have the following property for both $`\zeta=e+if`$ and $`\zeta=e-if`$. For every symmetry $`S`$ with $`SA\ne0`$ there is $`u\in W_b`$ with $`u(0)=0`$ and $`Su\ne0`$ such that all words of $`Su`$ are zero at the origin.

$`\mathcal O`$, $`e`$, $`f`$ and $`A`$ are those of the theorem on the [equation at a root](root-systems.md#statement). Fix $`\zeta`$ and a symmetry $`S`$ with $`SA\ne0`$.

## 1. Chains

For $`u\in W_b`$ and $`b'<0`$
```math
 P_{b'}\partial_\zeta u=(b-b')\,P_{b'}(\zeta\cdot y)u .                                                                 \tag{1}
```
Indeed $`(h-b')(\zeta\cdot y)u=(b-b')(\zeta\cdot y)u-\partial_\zeta u`$, the function $`(\zeta\cdot y)u`$ is in $`H^2`$, and the left side is orthogonal to $`W_{b'}`$.

A *chain* with $`n`$ jumps consists of numbers $`b=b_0,b_1,\dots,b_n<0`$ with $`b_i\ne b_{i-1}`$. It has the map
```math
 T=P_{b_n}(\zeta\cdot y)\,P_{b_{n-1}}(\zeta\cdot y)\cdots P_{b_1}(\zeta\cdot y) .
```
By (1) every word of $`A_0\in W_b`$ is a multiple of $`TA_0`$ for some chain, with the factor zero if two neighbours among its numbers are equal.

## 2. One jump and the lowest power

The [equation at a root](root-systems.md#statement) gives for each $`J`$ series $`F_0,\dots,F_J`$. They contain the powers $`t^r`$, $`r\in\mathbb Z`$, of a formal variable. Only their coefficients at $`\eta=0`$ matter here, and $`F_{0;r}\in W_b`$ is the coefficient of $`t^r`$ in $`F_0`$ at $`\eta=0`$.

**Lemma 1.** *Let $`F`$ be a solution of length $`J+1`$ at a level $`b_1`$ for these operators, and let $`SF_{0;r}=0`$ for $`r<r_0`$. Let $`b_1\ne b_2<0`$. There are a solution $`G`$ of length $`J`$ at $`b_2`$ and a number $`c\ne0`$ with $`SG_{0;r}=0`$ for $`r\le r_0`$ and*
```math
 SG_{0;r_0+1}=c\,P_{b_2}(\zeta\cdot y)\,SF_{0;r_0} .
```

*Proof.* [One jump](one-jump.md#statement) gives $`G`$ with $`G_{0}=-P_{b_2}\widehat{L_1}F_0`$. At $`\eta=0`$ the operator $`L_1`$ is, with a number $`c_0\ne0`$,
```math
 c_0\sum_{m\ge0}4^{-m}\binom{2m}m\,t^ms^{-m-\frac12}\Big((\zeta\cdot y)^m-\sum_aZ_a(\zeta\cdot R_a)^m\Big),
```
and $`\widehat{L_1}`$ has $`\beta^{m-\frac12}/\Gamma(m+\frac12)`$ in place of $`s^{-m-\frac12}`$, with $`\beta=b_2-b_1`$. The numbers in the bracket do not contribute, because $`P_{b_2}F_{0;r}=0`$ for $`b_2\ne b_1`$. The same holds for $`m=0`$. So with numbers $`c_m\ne0`$
```math
 SG_{0;r}=\sum_{m\ge1}c_m\,P_{b_2}(\zeta\cdot y)^mSF_{0;r-m} .
```
For $`r\le r_0`$ all terms are zero. For $`r=r_0+1`$ only $`m=1`$ is left. $`\square`$

## 3. One length

Fix $`J`$ and take the solution $`F`$ of length $`J`$ at the level $`b`$. $`F_0`$ at $`\eta=0`$ is a Laurent polynomial in $`t`$, and its value at some $`t_0\ne0`$ is a nonzero multiple of $`A`$. As $`SA\ne0`$, some $`SF_{0;r}`$ is not zero. Let $`r_0`$ be the least such $`r`$, and $`u=F_{0;r_0}\in W_b`$. All coefficients of a solution at $`\eta=0`$ are zero at the origin, so $`u(0)=0`$.

Let a chain with $`n\le J`$ jumps be given. Use Lemma 1 for one jump after the other. The result is a solution of length $`J-n`$ at $`b_n`$ with a coefficient $`g\in W_{b_n}`$ such that $`Sg`$ is a nonzero multiple of $`TSu`$. Again $`g(0)=0`$, and $`S`$ does not change the value at the origin. So $`(TSu)(0)=0`$.

## 4. All lengths

Let $`\mathcal V_J\subset W_b`$ be the set of all $`Su`$ with $`u\in W_b`$ and $`u(0)=0`$ such that $`(TSu)(0)=0`$ for all chains with at most $`J`$ jumps. It is a linear subspace, it is not zero by section 3, and $`\mathcal V_{J+1}\subset\mathcal V_J`$. As $`W_b`$ has finite dimension, $`\mathcal V_J`$ does not change for large $`J`$. So some $`Su\ne0`$ is in all $`\mathcal V_J`$. By section 1 all its words are zero at the origin. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/LevelDerivative`, `OneElectronWeight` |
| §2 | `Analysis/LevelChains` |
| §3, §4 | `Proofs/ZeroOnAllLevels` |

The statement is `ZeroOnAllLevels` in `Statements/OneElectron.lean`.
