# An expansion that is zero

If the [expansion on a cone](expansion.md) is zero in some directions, then the solution decays faster there. First it is smaller than every power of the distance, and then an estimate with a weight turns this into an exponential gain. The notation is that of the [overview](README.md#notation) and of the page on the expansion.

> **Theorem.** Let $`\mathcal C'\subset\mathcal C`$ be an open cone on which all expansions up to a grade vanish. Then for every $`u_i`$ up to this grade and every compact $`K\subset\mathcal C'`$ there is $`c>0`$ with
> ```math
>  e^{(D+c)r+c|y|}u_i\in L^2(X\in\mathbb R_+K).
> ```

Induct on the grade. Let $`u=u_i`$, and let $`f`$ be the right side of its equation,
```math
 (H_n-E)u=f,\qquad E=L-\tfrac12D^2 .
```
By induction $`f`$ has a better rate over $`\mathcal C'`$: $`e^{(D+s)r+s|y|}f`$ is in $`L^2`$ over compact sets of directions, with some $`s>0`$ for each of them. All sets below are over compact sets of directions in $`\mathcal C'`$. A function has *the order* $`B`$ if its norm over $`X\in RK`$ is at most $`CR^B`$ for $`R\ge1`$, for each such compact set $`K`$ of $`X\ne0`$.

## 1. Smaller than every power

**Lemma 1.** *$`e^{Dr}u`$ has every order $`B_0\in\mathbb R`$.*

*Proof.* By the [recursion](expansion.md#3-the-recursion), the averages $`I_R[a]`$ of $`u`$ have every negative order. Take one order that is low enough for $`B_0`$. Let $`k`$ be the number of derivatives in it, and choose a small $`\epsilon>0`$ that depends on $`k`$. We show: if $`e^{Dr}u`$ has an order $`B`$, then it has the order $`\max(B-\frac\epsilon2,B_0)`$. The start is the [polynomial bound](expansion.md#1-bounds-for-the-solution), Lemma 2 there. As $`\epsilon`$ is the same in all steps, finitely many of them give $`B_0`$.

For $`|y|\ge ar/2`$ the function $`e^{Dr}u`$ and its gradient are exponentially small by (2) of the [expansion](expansion.md#statement) and the bound for gradients there. So the cutoffs in the next two steps also restrict to $`|y|\le ar`$, where the bounds for rotations hold.

*The derivative along the radius.* Use the weighted identity with the weight $`Dr`$ for $`u`$ times a cutoff on the scale $`R`$. The second derivative of $`Dr`$ is not negative and is zero along the radius, and the other terms are $`O(R^{-2})`$. The right side contains derivatives of the cutoff, which are $`O(R^{-1})`$, times $`u`$ and $`\nabla u`$, and the source. So $`\partial_r(e^{Dr}u)`$ has the order $`B-1`$.

*The derivatives along the sphere.* They are $`r^{-1}L_{ab}`$. The operator $`L=L_{ab}`$ is antisymmetric, so $`\|L^jv\|^2\le\|L^{j-1}v\|\,\|L^{j+1}v\|`$ and
```math
 \|Lv\|^{k'+1}\le\|v\|^{k'}\,\|L^{k'+1}v\| .
```
Take for $`v`$ the function $`e^{Dr}u`$ times a cutoff. By the polynomial bound the last factor has an order $`A`$ that does not depend on $`k'`$. So for large $`k'`$ the norm of $`Lv`$ has the order $`B+\frac\epsilon2`$. Together $`\nabla_X(e^{Dr}u)`$ has the order $`B-1+\frac\epsilon2`$.

*Averages.* Take the average of $`e^{Dr}u`$ over balls of radius $`R^{1-\epsilon}`$ in $`X`$ with a smooth density. It differs from the function by $`R^{1-\epsilon}`$ times the gradient, so by the order $`B-\frac\epsilon2`$. Its value at a point $`X`$ is an average $`I_R[a]`$ with $`|a|_k\le CR^{\epsilon k+C}`$. By the choice of the order and of $`\epsilon`$ it has the order $`B_0`$. $`\square`$

**A weight for the electrons that stay.** The second polynomial bound has a weight $`e^{b|y|}`$ and some order. Lemma 1 has no weight and every order. By the Cauchy–Schwarz inequality and the bound for gradients
```math
 r^pe^{Dr+b|y|/2}u,\quad r^pe^{Dr+b|y|/2}\nabla u\ \in L^2\qquad\text{for every }p .                                              \tag{1}
```

## 2. An estimate for functions of the electrons that leave

For $`X\in\mathbb R^d`$, $`d=3m`$, let
```math
 F=Dr+B\log\frac rR-\sigma R\Big(\big(\tfrac Rr\big)^{1/4}+\eta\Big) ,                                                      \tag{2}
```
where $`\eta\ge0`$ is a smooth function of the direction $`X/r`$. The constants are chosen in the order $`B`$, $`\sigma`$, $`R`$: first $`B`$ large, then $`\sigma`$ small, then $`R`$ large.

**Lemma 2.** *There is $`C`$, which does not depend on $`B`$, $`\sigma`$ and $`R`$, such that for large $`B`$, small $`\sigma`$ and large $`R`$ every $`g\in H^2(\mathbb R^d)`$ with compact support in $`r\ge R`$ satisfies*
```math
 B\int e^{2F}|g|^2\le C\int r^2e^{2F}\big|(-\tfrac12\Delta+\tfrac12D^2)g\big|^2 .
```

*Proof.* The factor $`r/R`$ changes $`B`$ to $`B+1`$ in (2). So it is enough to bound $`B\int r^{-2}e^{2F}|g|^2`$ by the integral without the factor $`r^2`$. Put $`w=e^Fg`$, $`p=\nabla F`$ and
```math
 e^F(-\tfrac12\Delta+\tfrac12D^2)g=\mathcal Sw+\mathcal Aw,\qquad
 \mathcal S=-\tfrac12\Delta+\tfrac12(D^2-|p|^2),\qquad \mathcal Aw=p\cdot\nabla w+\tfrac12\Delta F\,w .
```
The computation for the [weighted identity](escape.md#the-weighted-identity), without the Coulomb energy, gives
```math
 2\operatorname{Re}\langle\mathcal Sw,\mathcal Aw\rangle=\int F''[\nabla w,\nabla\bar w]+\int\big(F''[p,p]-\tfrac14\Delta^2F\big)|w|^2 .
```
For the real function $`h=4D/(5r)`$ we have $`\|\mathcal Sw\|^2\ge-2\operatorname{Re}\langle hw,\mathcal Sw\rangle-\|hw\|^2`$. An integration by parts gives
```math
 -2\operatorname{Re}\langle hw,\mathcal Sw\rangle=-\int h|\nabla w|^2+\int\big(\tfrac12\Delta h+h(|p|^2-D^2)\big)|w|^2 .
```
Together
```math
 \|\mathcal Sw+\mathcal Aw\|^2\ge\|\mathcal Aw\|^2+\int\big(F''[\nabla w,\nabla\bar w]-h|\nabla w|^2\big)
   +\int\big(F''[p,p]+h(|p|^2-D^2)+\tfrac12\Delta h-h^2-\tfrac14\Delta^2F\big)|w|^2 .                                    \tag{3}
```

*The derivatives of $`F`$ in the variable $`X`$.* Let $`M=\sigma R`$, $`\tau=(R/r)^{1/4}\le1`$ and $`b=B+\frac14M\tau`$. Then

- the radial part of $`p`$ is $`D+b/r`$, and the part across the radius is at most $`CM/r`$;
- the radial entry of $`F''`$ is $`-\big(B+\frac5{16}M\tau\big)/r^2\ge-\frac54b/r^2`$, the mixed entries are at most $`CM/r^2`$, and the tangential block is at least $`(D-C\sigma)/r`$;
- $`M/r\le\sigma`$, $`b/r\le B/R+\sigma`$, and $`M^2/r\le\sigma M\tau\le4\sigma b`$, because $`R/r\le\tau`$.

*The terms with $`|w|^2`$.* Let $`\delta=B/R+\sigma`$. By the list
```math
 F''[p,p]\ge-\big(\tfrac54D^2+C\delta\big)\frac b{r^2},\qquad h(|p|^2-D^2)\ge\frac{4D}{5r}\cdot\frac{2Db}r=\tfrac85D^2\frac b{r^2} .
```
The other three terms are at most $`C/r^2`$ for large $`R`$. As $`\frac85-\frac54>\frac3{10}`$ and $`b\ge B`$, the sum is at least $`\frac14D^2B/r^2`$ for large $`B`$, small $`\sigma`$ and large $`R`$.

*The terms with $`\nabla w`$.* Let $`w_r`$ be the derivative along the radius and $`w_t`$ the rest of the gradient. In the tangential block $`h`$ takes away four fifths of $`D/r`$. So the integrand is at least $`\frac D{10r}|w_t|^2-\frac Cr|w_r|^2`$ for small $`\sigma`$. The definition of $`\mathcal A`$ and the list give $`D|w_r|\le|\mathcal Aw|+C\sigma|w_t|+\frac Cr|w|`$. For large $`R`$ and small $`\sigma`$ this bounds $`\frac Cr|w_r|^2`$ by $`|\mathcal Aw|^2+\frac D{20r}|w_t|^2+\frac C{r^3}|w|^2`$. The first two terms are absorbed in (3), and the last one by $`\frac14D^2B/r^2`$. $`\square`$

## 3. Components along the localized solutions

**Lemma 3.** *Let $`\varphi_1,\ldots,\varphi_N`$ be a basis of $`W`$ and $`\beta,\tau>0`$. There is a $`C`$ with*
```math
 \|U\|^2\le C\Big(\sum_j\big\|\langle\varphi_j,U(X,\cdot)\rangle\big\|^2+\|(T-\tfrac12\Delta_X)U\|^2+\|\nabla_XU\|^2\Big)+\tau\|e^{\beta|y|}U\|^2 .
```

*Proof.* For a function $`w(y)`$ alone, $`\|w\|^2\le C(\sum_j|\langle\varphi_j,w\rangle|^2+\|Tw\|^2)+\tau\|e^{\beta|y|}w\|^2`$. Otherwise there are $`w_n`$ of norm one with $`\langle\varphi_j,w_n\rangle\to0`$, $`Tw_n\to0`$ and bounded $`e^{\beta|y|}w_n`$. By [local compactness](ground-states.md#2-local-compactness) and the weight a subsequence converges to a localized solution of $`Tw=0`$ that is orthogonal to $`W`$ and has norm one. This is impossible. Now let $`\psi`$ be a smooth density on the unit ball in $`X`$. Use this for $`w=(U*\psi)(X,\cdot)`$ and integrate over $`X`$. Here $`Tw=\big((T-\frac12\Delta_X)U\big)*\psi+\frac12\nabla_XU*\nabla\psi`$, and $`\|U-U*\psi\|\le\|\nabla_XU\|`$. $`\square`$

## 4. The estimate over a cone

**Lemma 4.** *Let $`F`$ be the weight (2). Let $`v`$ in $`H^2`$ have compact support, over a compact set of directions, with $`r\ge R`$ and $`|y|\le ar`$ for a small $`a`$. Let $`\lambda>0`$. For large $`B`$, small $`\sigma`$ and large $`R`$:*
```math
 \|e^Fv\|\le C\,\|r\,e^{F+\lambda|y|}(H_n-E)v\| .
```

*Proof.* Let $`U=e^Fv`$ and apply Lemma 3. The derivatives of $`F-Dr`$ of the order $`j`$ are at most $`C(\sigma+B/R)r^{1-j}`$. So the [two estimates](two-estimates.md#setting) apply. The one for the electrons that stay bounds $`\|e^{\beta|y|}U\|`$ by $`C\|U\|`$ and the right side, so the last term is absorbed for a small $`\tau`$. Slow variation bounds $`\|\nabla_XU\|`$ by $`o(1)\|U\|`$ and the right side. In $`(T-\frac12\Delta_X)U`$ stand the source, the interaction $`V=O(1/r)`$, the drift $`\nabla F\cdot\nabla_XU`$ and $`\frac12(|\nabla F|^2-D^2-\Delta F)U=o(1)U`$, with $`o(1)`$ for $`R\to\infty`$ and $`\sigma\to0`$. The components are functions of $`X`$ alone: $`g_j=\langle\varphi_j,v(X,\cdot)\rangle`$ satisfies
```math
 (-\tfrac12\Delta_X+\tfrac12D^2)g_j=\big\langle\varphi_j,(H_n-E)v-Vv\big\rangle .
```
Lemma 2 gives $`\|e^Fg_j\|\le CB^{-1/2}\|re^F(\cdot)\|`$ for the right side. As $`rV`$ is bounded, the term with $`V`$ is at most $`CB^{-1/2}\|U\|`$. A large $`B`$ absorbs it. $`\square`$

## 5. The exponential gain

Let $`\nu`$ be a direction in $`\mathcal C'`$. Choose a small cone about $`\nu`$ and $`\eta`$ in (2) with $`\eta=0`$ on its axis and $`\eta\ge1`$ at its side. Let $`\lambda`$ be small, and let $`\varrho\ge512R`$. Cut $`u`$ off to $`R\le r\le2\varrho`$, to this cone, and to $`|y|\le ar`$. For the function $`v`$ that remains, $`(H_n-E)v`$ consists of $`f`$ times the cutoff and of the terms with derivatives of the cutoffs. We bound them in the norm of Lemma 4, for small $`\sigma`$.

- *The source.* It has the weight $`e^{(D+s)r+s|y|}`$, and $`F\le Dr+B\log\frac rR`$. So this part is at most $`Ce^{-\frac34\sigma R}`$.
- *Near $`r=R`$ and at the side of the cone.* There $`(R/r)^{1/4}+\eta\ge\frac34`$. By (1) the powers of $`r`$ do no harm, so this part is at most $`Ce^{-\frac34\sigma R}`$.
- *Near $`|y|=ar`$.* A part of the weight $`e^{b|y|/2}`$ in (1) is left, and it is at least $`e^{\sigma r}`$. So this part is at most $`Ce^{-\sigma R}`$.
- *Near $`r=\varrho`$.* By (1) this part tends to zero for $`\varrho\to\infty`$.

Let $`\varrho\to\infty`$. For $`256R\le r\le512R`$ and near the axis $`(R/r)^{1/4}\le\frac14`$ and $`\eta\le\frac18`$, so $`F\ge Dr-\frac38\sigma R`$. By Lemma 4 the norm of $`e^{Dr}u`$ over this shell, for $`|y|\le\frac a2r`$, is at most $`Ce^{-\frac38\sigma R}`$. This is a gain by a factor $`e^{-cr}`$. Sum over $`R=2^j`$. For $`|y|\ge\frac a2r`$ the weight in $`y`$ of the solution, (2) of the [expansion](expansion.md#statement), contains such a gain. An interpolation with this weight restores a weight in $`y`$. Finitely many of these cones cover $`K`$. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/ZeroExpansion`, `RotationInterpolation`, `FarPotential`, `SectorGradient`, `ScaledAverage`, `FlatAverages`, `FlatOrders`, `DistancePowers` |
| §2 | `Analysis/FreeFlatAlgebra`, the files `Analysis/Flat…Geometry`, `FlatPointwiseEnergy`, `FlatIntegration`, `ScalarFlatProof` |
| §3 | `Analysis/ComponentControl` |
| §4 | `Analysis/FlatComponents`, `Proofs/FlatPatch` |
| §5 | `Analysis/ConeMoments`, `ShellCutoff`, `Proofs/ExponentialGain` |

The result is `IsConeSystem.hasFasterDecay_of_isZeroOn` in `Proofs/ConeExpansion.lean`.
