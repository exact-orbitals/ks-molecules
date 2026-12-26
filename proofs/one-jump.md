# One jump between levels

A solution of the [equation at a root](root-systems.md#statement) for one level $`b`$ of one electron gives a solution of the same equation for every other level $`b'`$. It is read from a transform in the variable $`s`$. The transform has a second variable $`z`$, its order. Therefore nothing has to be continued in the first variable, and only energies on one parallel of the real axis and the two levels enter. The notation is that of the [overview](README.md#notation) and of the page on the equation at a root.

## Statement

Let $`b,b'<0`$ be two different energies, $`\beta=b'-b`$, and let $`L_1,L_2,\dots`$ be the operators and $`b_0`$ the level of the [definition](root-systems.md#statement).

> **Theorem.** Let $`F_0,\dots,F_{J+1}`$ be a solution of length $`J+1`$ at the level $`b`$. There is a solution $`G_0,\dots,G_J`$ of length $`J`$ at the level $`b'`$, for the same operators and the same $`b_0`$. For $`|\delta|\le J`$ its first series is
> ```math
>  G_{0;r,\delta,0,0}=-P_{b'}\,\big(\widehat{L_1}F_0\big)_{r,\delta},
> ```
> where $`P_{b'}`$ is the projection to $`W_{b'}`$, and $`\widehat{L_1}`$ has $`\beta^{\nu-1}/\Gamma(\nu)`$ in place of $`s^{-\nu}`$.

For $`\beta<0`$ the power $`\beta^{\nu-1}`$ is the principal one, with $`\arg\beta=\pi`$. This is the limit from the upper half-plane, where the path below lies. In the proof write $`\gamma=b-b_0`$. So the equation at the level $`b`$ is
```math
 (\partial_s+h-b)\,F_j=-\sum_{i=1}^jL_iF_{j-i}\qquad\text{with }\partial_s-\gamma\text{ in place of }\partial_s\text{ in }L_i,                 \tag{1}
```
and the one at the level $`b'`$ has $`\partial_s-\gamma-\beta`$ in the operators.

## Finitely many equations for each coefficient

Fix $`q=(j,r,\delta)`$ with $`j+|\delta|\le J+1`$ and write $`F_q=\sum_{k,a}s^{k/2}(\log s)^aF_{j;r,\delta,k,a}`$. The right side of (1) at $`q`$ is
```math
 -S_q,\qquad S_q=\sum_{i=1}^j\sum_x c_{x}\,P_x(y)\,s^{m_x/2}(\partial_s-\gamma)^{n_x}F_{q'},\qquad
 q'=(j-i,\ r-r_x,\ \delta-\kappa_x+\nu_x),
```
where $`x`$ runs over the terms of $`L_i`$ with $`\kappa_x\le\delta`$, and $`c_x`$ is the integer from $`\partial_\eta^{\nu_x}`$. Three facts make this a finite system of ordinary equations in $`s`$.

- *The sum is finite.* The series $`F_{q'}`$ is zero if $`r-r_x`$ is below the lower bound of (a). So $`r_x`$ is bounded above and below, $`\kappa_x\le\delta`$ takes finitely many values, and each pair $`(r_x,\kappa_x)`$ belongs to finitely many terms.
- *The system does not leave the range where (1) holds.* From $`|\nu_x|\le i`$ one has $`(j-i)+|\delta-\kappa_x+\nu_x|\le j+|\delta|\le J+1`$. The derivatives in $`\eta`$ are paid for by the steps in $`j`$.
- *It is triangular.* $`q'`$ has the first index $`j-i<j`$. So the equations are solved for $`j=0,1,\dots`$, and each needs finitely many earlier ones.

So from here on only the variable $`s`$ matters. $`F`$ and $`S`$ stand for $`F_q`$ and $`S_q`$, with $`k`$ and $`a`$ bounded above, and
```math
 (\partial_s+h-b)F=-S .                                                                                             \tag{2}
```

## The transform of all orders

Let $`g_a(w,x)=(-d/dw)^a\,x^{w-1}/\Gamma(w)`$ for $`x\ne0`$, $`\operatorname{Im}x\ge0`$, with the principal power. It is entire in $`w`$, and $`x\,g_a(w)=w\,g_a(w+1)-a\,g_{a-1}(w+1)`$. The transform of $`s^{-w}(\log s)^a`$ at the point $`x`$ is $`g_a(w,x)`$. Let $`H(z,x)`$ be the transform of $`s^{-z}F`$, that is
```math
 H(z,x)=\sum_{k,a}g_a\big(z-\tfrac k2,x\big)F_{k,a}.                                                                      \tag{3}
```
This sum is used at one point $`x`$ only, the start of the path. At the other points $`H`$ is *defined* by sums
```math
 H(z,x+d)=\sum_{m\ge0}\frac{d^m}{m!}H(z-m,x).                                                                         \tag{4}
```
Formula (4) is the Taylor series of $`H`$ in $`x`$, since $`\partial_xg_0(w)=g_0(w-1)`$. But no continuation in $`x`$ is assumed: a function of $`z`$ alone moves along the path as long as (4) converges. Three rules hold at the start, and (4) carries them along:

- $`s^{n/2}F`$ has the transform $`H(z-\tfrac n2,x)`$,
- $`\partial_sF`$ has the transform $`zH(z+1,x)-xH(z,x)`$,
- a bounded operator $`T`$ takes the transform of $`F`$ to that of $`TF`$.

By (2) the transform solves, at each point of the path and for all $`z`$,
```math
 (h-b-x)\,H(z,x)=-zH(z+1,x)-H_S(z,x).                                                                                 \tag{5}
```

**The path.** Take a small $`\mu>0`$. The path starts at $`x=i\mu`$, goes in $`M`$ equal real steps to $`x=i\mu+\beta`$, and ends with the one step $`-i\mu`$ to $`x=\beta`$. "Bounded" below means: for $`z`$ in a fixed ball, with a constant that depends on the ball.

**The start.** Let $`R`$ be the reduced inverse of $`h-b`$ and $`16\mu\Vert R\Vert\le1`$. The coefficients of (2) give
```math
 \Vert F_{k-2m,a}\Vert\le C_k\,m!\,(4\mu)^{-m},
```
if $`S`$ has this bound. Since $`|g_a(w+m,i\mu)|\le C(3\mu)^m/m!`$, the terms of (3) are at most $`C(3/4)^m`$. So $`H(\cdot,i\mu)`$ is entire. The next step bounds $`H(z-m,i\mu)`$ for large $`m`$.

**The steps.** There is a constant $`C_\mu`$ with $`\Vert u\Vert\le C_\mu\Vert(h-b-x)u\Vert`$ for all $`x`$ on the segment and all $`u`$ for which the right side is defined. This is an a priori bound for solutions that are already there. It does not say that $`h-b-x`$ has an inverse, and nothing more is needed, because (4) gives the solutions. It holds near each real energy by the reduced inverse and a Neumann series, and on the segment by compactness. So (5) at $`z-m-1`$ gives $`H(z-m-1)`$ from $`H(z-m)`$, and with $`4\varrho C_\mu\le1`$
```math
 \Vert H(z-m,x)\Vert\le C\,m!\,\varrho^{-m}.
```
For steps of length at most $`\varrho/2`$ the terms of (4) are at most $`C2^{-m}`$, and $`H(\cdot,x+d)`$ is entire. $`M`$ is chosen after $`\varrho`$.

**The end.** The last step has the length $`\mu`$, so a bound by $`m!\,\mu^{-m}`$ alone is not enough. Let $`R`$ be the reduced inverse of $`h-b'`$ with $`16\mu\Vert R\Vert\le1`$, and $`P`$ the projection to the level $`b'`$, with $`P=0`$ if $`b'`$ is no level. At $`x=i\mu+\beta`$ equation (5) says
```math
 i\mu\,PH(z)=P\big(zH(z+1)+H_S(z)\big),\qquad (1-P)H(z)=R\big(i\mu H(z)-zH(z+1)-H_S(z)\big).
```
Use both at $`z-n`$ with $`n=m+1`$. In the first one the factor is $`|z-n|/\mu`$, and
```math
 |z-n|\,(n+1)^2\le n^2(n-1)\qquad\text{for }\operatorname{Re}z>4,\ n\ge|z|^2+4 .
```
So the product of these factors is at most $`C\,m!\,\mu^{-m}(m+1)^{-2}`$. The second one is small by $`16\mu\Vert R\Vert\le1`$. Together, for $`\operatorname{Re}z>c`$,
```math
 \Vert H(z-m,i\mu+\beta)\Vert\le C\,m!\,\mu^{-m}(m+1)^{-2},
```
if $`H_S`$ has this bound for $`\operatorname{Re}z>c-1`$. So (4) converges at $`x=\beta`$ in the half-plane $`\operatorname{Re}z>c`$ and is analytic there.

**The left half-plane.** Write $`H(z)=H(z,\beta)`$. For $`\operatorname{Re}z>c`$ equation (5) at $`x=\beta`$ splits into
```math
 PH(z)=-\frac{PH_S(z-1)}{z-1},\qquad(1-P)H(z)=-R\big(zH(z+1)+H_S(z)\big).
```
Let $`\sin(2\pi z)^NH_S(z)`$ be equal to an entire function. Then $`\sin(2\pi z)^{N+1}PH(z)`$ is entire by the first formula. In the second one $`H(z+1)`$ stands on the right side, so $`\sin(2\pi z)^{N+1}(1-P)H`$ extends from $`\operatorname{Re}z>c-n`$ to $`\operatorname{Re}z>c-n-1`$, for each $`n`$. So $`\sin(2\pi z)^{N+1}H(z)`$ is entire: $`N`$ grows by at most one in each equation. The poles of $`H`$ lie at the numbers $`k/2+1`$ with $`k\in\mathbb Z`$, their orders are at most $`N+1`$, and they are bounded above, because $`H`$ is analytic for $`\operatorname{Re}z>c`$.

**One path.** For finitely many equations one $`\mu`$, one $`\varrho`$ and one $`M`$ are enough. Different $`j`$ use different spaces (below), but there are only $`J+2`$ of them. So $`H_q`$ exists for all $`q`$, one $`j`$ after the other, with the same path.

**Uniqueness.** $`F=0`$ gives $`H=0`$ by (3), (4) and the identity theorem in $`z`$. So every linear relation $`TF+T'(\partial_sF+S)=0`$ with bounded operators $`T,T'`$ passes to $`TH(z)+T'(zH(z+1)-\beta H(z)+H_S(z))=0`$.

## The new series

Let $`V_{k,a}`$ be the polar parts of $`H`$:
```math
 V_{k,a}=\frac1{2\pi i\,a!}\oint\big(z-\tfrac k2-1\big)^aH(z)\,dz\qquad\text{around }\tfrac k2+1 .
```
Then $`k`$ and $`a`$ are bounded above. The shift by $`n/2`$ is again the multiplication by $`s^{n/2}`$, and $`zH(z+1)-\beta H(z)`$ has the polar parts $`(\partial_s-\beta)V`$. So every relation for $`F`$ holds for $`V`$ with $`\partial_s-\beta`$ in place of $`\partial_s`$. This gives (1) at the level $`b'`$, with $`\gamma+\beta`$ in the operators, for the same indices $`j+|\delta|\le J+1`$.

$`F_0`$ is one coefficient $`v`$ at $`s^0`$ for each $`r,\delta`$. Its transform $`\beta^{z-1}/\Gamma(z)\,v`$ is entire, so $`V_0=0`$. This is where one order is lost: put
```math
 G_{j;r,\delta}=V_{j+1;r,\delta}\quad\text{if }j+|\delta|\le J,\qquad G_{j;r,\delta}=0\quad\text{otherwise.}
```
Equation (1) for $`V_{j+1}`$ has the terms $`L_iV_{j+1-i}`$ with $`1\le i\le j+1`$. The last one is zero, and the others are $`L_iG_{j-i}`$, since all their indices stay in the range. So (d) holds for $`G`$ up to $`J`$. The powers of $`t`$ have the old lower bound, because $`F_q=0`$ gives $`V_q=0`$. For fixed $`j`$ and $`r`$ only finitely many $`\delta`$ have $`G_{j;r,\delta}\ne0`$, so there is one upper bound for $`k`$ and $`a`$ for all $`\delta`$, and (a) holds.

**The first series.** $`V_1`$ solves (1) without a right side. From the highest power of $`s`$ down, the equation gives that $`V_1`$ does not depend on $`s`$ and lies in the level. Its value is $`P V_{1;0,0}`$, the residue of $`PH_1`$ at $`z=1`$. By the first formula for the left half-plane $`(z-1)PH_1(z)=-PH_S(z-1)`$ with $`S=L_1F_0`$. Here $`H_S`$ is entire, because $`L_1`$ has no $`\partial_s`$ and is a finite sum of powers of $`s`$ on $`F_0`$. So the residue is $`-PH_S(0)=-P\widehat{L_1}F_0`$, because at $`z=0`$ the rule gives $`s^{m/2}\mapsto\beta^{-m/2-1}/\Gamma(-m/2)`$. This is (c) and the formula for $`G_0`$.

**The spaces.** $`F_j`$ is a function in $`L^2`$ with the weight $`e^{\kappa_j|y|}`$, where $`w\ge\kappa_0>\kappa_1>\dots>0`$ and $`\kappa_0<\sqrt{-2\max(b,b')}`$. Multiplication by a polynomial is bounded from the weight $`\kappa_i`$ to a smaller one. In each of these spaces the equation $`(h-L)u=g`$ is given by test functions, so it is a closed linear relation, and all of the above applies. The common weight of $`G`$ in (b) is $`\kappa_{J+1}`$. Continuous functions in $`H^2`$ come back from the equation by the next item.

**The value at the origin.** At one low energy $`-c`$ the operator $`h+c`$ has a bounded inverse in the space with the weight, and its values are continuous functions that are bounded at every point. So $`u(0)=e\big(g+(L+c)u\big)`$ with one bounded functional $`e`$, for every solution of $`(h-L)u=g`$ and every $`L`$. With (1) the condition $`F_{j;r,0}(0)=0`$ becomes a relation as above between $`F_{j;r,0}`$ and $`\partial_sF_{j;r,0}+S`$. The other $`\delta`$ enter only through $`S`$, and nothing is asked about their values at the origin. The relation passes to $`V_{j;r,0}`$ and says there that $`V_{j;r,0}(0)=0`$, which is (e). $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| Finitely many equations | `Analysis/WeightedOperator`, `LevelSystems`, `SeriesSystems` |
| The transform of all orders | `Analysis/PowerKernel`, `SeriesTransform`, `SeriesSolution`, `JumpPaths` |
| The new series | `Analysis/PolarParts` |

The statement is `OneJump` in `Statements/Levels.lean`, and the proof is `oneJump` in `Proofs/OneJump.lean`.
