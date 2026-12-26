# The levels of one electron

The last electron that is left is described by $`h=-\frac12\Delta-V`$ on $`\mathbb R^3`$. This page collects what the proof needs about $`h`$ below zero: its eigenvalues, the decay of its eigenfunctions, and the inverse of $`h-L`$ off the eigenfunctions. The notation is that of the [overview](README.md#notation).

## Statement

For $`b<0`$ let $`W_b`$ be the space of the continuous functions $`u\in L^2(\mathbb R^3)`$ that solve $`(h-b)u=0`$ in the sense of distributions. A *level* is a number $`b<0`$ with $`W_b\ne0`$.

> **Lemma 1 (levels).** Below every $`c<0`$ there are only finitely many levels. Every $`W_b`$ has finite dimension. If $`u\in W_b`$ and $`t<\sqrt{-2b}`$, then $`e^{t|y|}u\in L^2`$.

> **Lemma 2 (reduced inverse).** Let $`L<0`$ and $`0\le t<\sqrt{-2L}`$. There is a constant $`C`$ such that for every $`f\perp W_L`$ with $`e^{t|y|}f\in L^2`$ the equation $`(h-L)v=f`$ has a continuous solution $`v\perp W_L`$ in $`H^2`$ with
> ```math
>  \|e^{t|y|}v\|+\|e^{t|y|}\Delta v\|+\sup_ye^{t|y|}|v(y)|\le C\,\|e^{t|y|}f\| .
> ```

If $`L`$ is no level, then $`W_L=0`$, and every $`f`$ is allowed. The solution is unique, since the difference of two solutions is in $`W_L`$ and orthogonal to it.

## 1. The estimate outside a ball

Let $`L<0`$ and $`t^2/2<-L`$. There are $`R`$ and $`C`$ such that for every number $`b\le L`$, every $`u\in H^2`$ and every bounded smooth $`a>0`$ with $`|\nabla a|\le t\,a`$
```math
 \|a u\|^2+\|\nabla(a u)\|^2+\|a\nabla u\|^2\le C\Big(\|a(h-b)u\|^2+\int_{|y|<R}|a u|^2\Big).                              \tag{1}
```

*Proof.* Take the inner product of $`(h-b)u`$ with $`a^2u`$. With $`w=au`$, integration by parts gives
```math
 \tfrac12\int|\nabla w|^2-b\int|w|^2-\tfrac12\int|\nabla a|^2|u|^2-\int V|w|^2=\operatorname{Re}\int a\,(h-b)u\,\bar w .
```
The third term is at most $`\frac{t^2}2\int|w|^2`$. Let $`4\epsilon=-L-t^2/2`$ and choose $`R`$ with $`V\le\epsilon`$ for $`|y|\ge R`$. In the ball Hardy's inequality gives
```math
 \int_{|y|<R}V|w|^2\le\Big(\int V^2|w|^2\Big)^{1/2}\Big(\int_{|y|<R}|w|^2\Big)^{1/2}\le\tfrac14\int|\nabla w|^2+C\int_{|y|<R}|w|^2 .
```
The right side of the identity is at most $`\epsilon\int|w|^2+C\|a(h-b)u\|^2`$. So $`\frac14\int|\nabla w|^2+2\epsilon\int|w|^2`$ is bounded by the right side of (1). The last term on the left follows from $`a\nabla u=\nabla w-u\nabla a`$. $`\square`$

**Exponential weights.** Let $`\langle y\rangle=\sqrt{1+|y|^2}`$. For $`t\ge0`$ and $`s>0`$ the function $`a_s=\exp\big(t\langle y\rangle/(1+s\langle y\rangle)\big)`$ is bounded and $`|\nabla a_s|\le t\,a_s`$. On the ball $`a_s\le e^{t(1+R)}`$ for all $`s`$. Use (1) with $`b=L`$, and let $`s\to0`$. If $`u\in H^2`$ and $`e^{t|y|}(h-L)u\in L^2`$, then
```math
 \|e^{t|y|}u\|+\|e^{t|y|}\nabla u\|+\|e^{t|y|}\Delta u\|\le C\big(\|e^{t|y|}(h-L)u\|+\|u\|\big).                       \tag{2}
```
For the Laplacian use $`\Delta u=-2(h-L)u-2(V+L)u`$ and Hardy's inequality for $`a_su`$.

## 2. The inverse of $`h+c`$

By Hardy's inequality the form of $`h+c`$ on $`H^1`$ is bounded and at least $`\frac14\|\nabla u\|^2+\|u\|^2`$ for large $`c`$. So for every $`f\in L^2`$ there is one $`Bf\in H^1`$ with $`(h+c)Bf=f`$. The operator $`B`$ on $`L^2`$ is bounded, symmetric and positive. As $`VBf\in L^2`$, the function $`Bf`$ is in $`H^2`$, and every $`\varphi\in H^2`$ is $`B(h+c)\varphi`$.

*A function $`u\in L^2`$ with $`(h+c)u=f`$ in the sense of distributions is $`Bf`$.* The difference $`d`$ is orthogonal to $`(h+c)\varphi`$ for all test functions $`\varphi`$. By Hardy's inequality this passes to all $`\varphi\in H^2`$, and for these $`(h+c)\varphi`$ is every function in $`L^2`$. So $`d=0`$.

In particular every $`u\in W_b`$ is $`(b+c)Bu`$. So $`W_b\subset H^2`$, the levels are above $`-c`$, and the spaces $`W_b`$ for different $`b`$ are orthogonal.

## 3. Proof of Lemma 1

The decay is (2) with $`L=b`$ and $`(h-b)u=0`$.

Suppose that there are infinitely many levels below $`c_0<0`$, or that some $`W_b`$ has infinite dimension. In both cases there is an orthonormal sequence $`u_k`$ of eigenfunctions with levels $`b_k\le c_0`$. By section 2 the levels are bounded below, so we may assume that $`b_k`$ converges. By (1) with $`a=1`$ the $`u_k`$ are bounded in $`H^1`$. By [local compactness](ground-states.md#2-local-compactness) we may assume that they converge in $`L^2`$ on every ball. Now use (1) for the differences, where
```math
 (h-b_k)(u_k-u_l)=(b_k-b_l)\,u_l .
```
The right side of (1) tends to zero for $`k,l\to\infty`$. So $`\|u_k-u_l\|\to0`$. But $`\|u_k-u_l\|^2=2`$. $`\square`$

## 4. Proof of Lemma 2

Choose $`c>-L`$ large as in section 2, and put $`\kappa=c+L>0`$ and $`A=1-\kappa B`$. For $`w\in L^2`$
```math
 (h-L)Bw=w-\kappa Bw=Aw .                                                                                                \tag{3}
```
$`A`$ is bounded and symmetric, and by section 2 its kernel is $`W_L`$.

**Compactness.** Let $`w_k`$ be bounded with $`Aw_k\to0`$. Then a subsequence converges. Indeed $`u_k=Bw_k`$ is bounded in $`H^1`$, so a subsequence converges in $`L^2`$ on every ball. By (3) and (1) with $`a=1`$, for the differences, it converges in $`L^2`$. So $`w_k=Aw_k+\kappa u_k`$ converges too.

**The inverse in $`L^2`$.** There is $`m`$ with $`\|w\|\le m\|Aw\|`$ for all $`w\perp W_L`$. Otherwise there are $`w_k\perp W_L`$ of norm one with $`Aw_k\to0`$. The limit of a subsequence has norm one, is orthogonal to $`W_L`$ and is in the kernel $`W_L`$. This is impossible. So the range of $`A`$ is closed. As $`A`$ is symmetric, the range is the orthogonal complement of $`W_L`$.

Now let $`f\perp W_L`$ be in $`L^2`$. Take $`w\perp W_L`$ with $`Aw=f`$ and $`v=Bw`$. By (3) $`(h-L)v=f`$, and $`\|v\|\le C\|f\|`$. As $`B`$ is symmetric and maps $`W_L`$ into itself, $`v\perp W_L`$.

**The weight.** If $`e^{t|y|}f\in L^2`$, then (2) bounds $`v`$, $`\nabla v`$ and $`\Delta v`$ with this weight by $`\|e^{t|y|}f\|`$.

**The bound at a point.** Every $`g\in H^2(\mathbb R^3)`$ is continuous and $`|g(y)|\le C(\|g\|+\|\Delta g\|)`$, because $`(1+|\xi|^2)^{-1}`$ is in $`L^2(\mathbb R^3)`$. Use this for $`g=\zeta(\cdot-y)\,v`$ with a cutoff $`\zeta`$ in the unit ball, $`\zeta(0)=1`$. In the unit ball about $`y`$ the weight $`e^{t|\cdot|}`$ is at least $`e^{-t}e^{t|y|}`$. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/ExteriorEstimate`, `ExteriorWeight` |
| §2 | `Analysis/ShiftedInverse` |
| §3 | `Analysis/OneElectronLevelsCore`, `OneElectronLevels` |
| §4 | `Analysis/ReducedOperator`, `H2Continuity`, `Proofs/ReducedInverse` |

The statements are `OneElectronLevels` and `ReducedInverse` in `Statements/Shared.lean`.
