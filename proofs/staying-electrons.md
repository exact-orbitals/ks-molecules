# When at most two electrons stay

In the last removals one or two electrons stay near the nuclei. They are described by solutions of $`H_qw=Lw`$ that decay. This page shows that all these solutions have one common exponential weight, and that $`H_q-L`$ has an inverse off them that costs only a little of a weight. The number $`L`$ may lie in the continuous spectrum of $`H_q`$. The notation is that of the [overview](README.md#notation).

## Statement

Let $`q\ge0`$, let $`L`$ be a real number, and let $`y=(y_1,\dots,y_q)`$ be the positions of $`q`$ electrons. A *localized solution* is a function $`w\in H^1(\mathbb R^{3q})`$ that solves $`H_qw=Lw`$ in the sense of distributions and satisfies $`e^{b|y|}w\in L^2`$ for some $`b>0`$. No symmetry is assumed. $`W`$ is the space of all localized solutions, and
```math
 N=N(y)=\Big(1+\sum_j|y_j|^4\Big)^{1/4},\qquad cN\le1+|y|\le CN .
```

> **Lemma 1 (common weight).** Let $`q\le2`$ and $`L<0`$. There is $`b>0`$ with $`e^{b|y|}w\in L^2`$ for all $`w\in W`$.

> **Lemma 2 (estimate off the localized solutions).** Let $`b_0>0`$ and $`e^{b_0N}w\in L^2`$ for all $`w\in W`$. Then $`W`$ has finite dimension. For $`0\le d'<d''<b_0`$ there is $`C`$ such that for every $`v\in H^2`$ with $`v\perp W`$ and $`e^{d''N}v\in L^2`$
> ```math
>  \|e^{d'N}v\|\le C\,\|e^{d''N}(H_q-L)v\| .
> ```

In Lemma 2 the numbers $`q`$ and $`L`$ are arbitrary.

## 1. The common weight

For $`q=0`$ there is nothing to prove. Let $`q`$ be one or two, and let $`w\ne0`$ be a localized solution. Give the electrons different spins: the antisymmetric function $`\Psi`$ with the component $`w(y)`$ for one choice of different spins, the component $`-w(y_2,y_1)`$ for the exchanged spins if $`q=2`$, and zero for all other spins is a localized eigenvector of $`H_q`$ with the energy $`L`$.

By the [theorem on escape](escape.md#statement) $`\Psi`$ has escape data with a rate $`D`$ and $`m\ge1`$ electrons that leave, and $`e^{t|y|}\Psi\in L^2`$ for all $`t<D`$. At most one electron stays. So by the [lemma on the ion](ion-at-infinity.md#statement) the number $`L'=L+\frac12D^2`$ is zero, or it is negative and a [level of one electron](one-electron.md#statement). As $`L'>L`$, and as there are only finitely many levels below $`L/2`$, there is $`\delta>0`$ that depends only on $`L`$ with $`L'-L\ge\delta`$. So $`D\ge\sqrt{2\delta}`$ for every $`w`$, and every $`b<\sqrt{2\delta}`$ is a common weight. $`\square`$

## 2. An estimate with a weight

For all $`0\le d'<d''`$ there are $`R`$ and $`C`$ such that for every $`v\in H^2`$ with $`e^{d''N}v\in L^2`$
```math
 \|e^{d'N}v\|^2\le C\Big(\|e^{d''N}(H_q-L)v\|^2+\int_{|y|<R}|v|^2\Big).                                                 \tag{1}
```

*Proof.* We may assume that the right side is finite. Let $`\lambda=\frac12(d'+d'')`$, $`F=\lambda(N-\sqrt N)`$ and $`u=e^Fv`$. This is the weight of [section 2 of the two estimates](two-estimates.md#2-the-weight-for-the-electrons-that-stay) without the electrons that leave, and the properties of $`N`$ that are stated there give three facts.

- $`F`$ is convex, and $`F''[\nabla F,\nabla F]\ge cN^{-3/2}`$ for $`N\ge2`$. The term $`-\sqrt N`$ gives this lower bound.
- The repulsion between the electrons has the good sign in the [weighted identity](escape.md#the-weighted-identity) at every point.
- The nuclei contribute at most $`C\big(N^{-2}+N^{-3}h\big)|u|^2`$ with $`h=\sum_{j,a}|y_j-R_a|^{-2}`$, and $`|\Delta^2F|\le CN^{-2}`$.

The identity is for functions with compact support. So cut off first. The errors of the cutoff vanish in the limit, because $`\lambda<d''`$. With $`2ab\le a^2+b^2`$ this gives
```math
 c\int N^{-3/2}|u|^2\le\|e^F(H_q-L)v\|^2+C\int\big(N^{-2}+N^{-3}h\big)|u|^2 .
```
Hardy's inequality in each $`y_j`$ and the energy estimate for the weight $`F-\frac32\log N`$ bound the last term:
```math
 \int N^{-3}h|u|^2\le C\Big(\int N^{-3}|u|^2+\|e^F(H_q-L)v\|^2\Big).
```
For $`\epsilon>0`$ we have $`N^{-2}\le\epsilon N^{-3/2}`$ outside a ball. Take $`\epsilon`$ small. This bounds $`\int N^{-3/2}|u|^2`$ by the right side of (1), since $`F\le d''N`$ and $`F`$ is bounded on the ball. As $`d'<\lambda`$, we have $`e^{2d'N}\le CN^{-3/2}e^{2F}`$. $`\square`$

The sign of $`L`$ plays no role. The number $`L`$ enters only in the energy estimate.

## 3. Limits of nearly exact solutions

*Let $`d>0`$, and let $`v_k\in H^2`$ be bounded in $`L^2`$ with $`e^{dN}v_k\in L^2`$ and $`\|e^{dN}(H_q-L)v_k\|\to0`$. Then a subsequence converges in $`L^2`$ to a localized solution.*

*Proof.* By (1) the functions $`e^{dN/2}v_k`$ are bounded in $`L^2`$. By the energy bound, $`v_k`$ is bounded in $`H^1`$. By [local compactness](ground-states.md#2-local-compactness) a subsequence converges in $`L^2`$ on every ball, and by the weight it converges in $`L^2`$. The weight and the equation pass to the limit. $`\square`$

## 4. Proof of Lemma 2

*Finite dimension.* Suppose that $`W`$ contains an orthonormal sequence $`w_k`$. It satisfies the assumptions of section 3 with $`d=b_0`$, so a subsequence converges. An orthonormal sequence has no such subsequence.

*The estimate.* First let $`d>0`$. There is $`C`$ with
```math
 \|v\|\le C\,\|e^{dN}(H_q-L)v\|\qquad\text{for }v\in H^2,\ v\perp W,\ e^{dN}v\in L^2 .
```
Otherwise there are such $`v_k`$ with norm one for which the right side tends to zero. By section 3 a subsequence converges to some $`w\in W`$. The limit has norm one and is orthogonal to $`W`$, which is impossible. Now use this with $`d=d''`$ for the last term in (1). $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/LocalizedSpinLift`, `LevelSeparation`, `CommonWeight` |
| §2 | `Analysis/QuarticNorm`, `StayingWeight`, and `exists_weight_estimate` in `Proofs/KernelEstimate` |
| §§3 and 4 | `Proofs/KernelEstimate` |

The statements are `CommonWeight` and `KernelEstimate` in `Statements/Expansion.lean`.
