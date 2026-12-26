# The equation at a root

Let $`x`$ be the position of an electron that leaves. On a complex line the square $`x\cdot x`$ has a root. Near this root a [formal solution](formal-solutions.md) becomes a series in a variable $`s`$ that solves an equation with the operator $`h-b`$ of the last electron. This page constructs these series. The proof is algebra with formal series: no function is continued from infinity to the complex root, and no series has to converge. The notation is that of the [overview](README.md#notation), and $`h=-\frac12\Delta-V`$ and $`W_b`$ are as on the page on [one electron](one-electron.md).

## Statement

**Series.** Let $`d\in\mathbb N`$. A *series* is a formal sum
```math
 F=\sum_{r,\delta,k,a}t^r\eta^\delta s^{k/2}(\log s)^a\,F_{r,\delta,k,a}(y),\qquad r,k\in\mathbb Z,\ \ \delta\in\mathbb N^d,\ \ a\in\mathbb N .
```

**Operators.** The operators of the equation are
```math
 L_i=\sum_xP_x(y)\,t^{r_x}\eta^{\kappa_x}s^{m_x/2}\,\partial_s^{\,n_x}\,\partial_\eta^{\nu_x},\qquad i=1,2,\dots,
```
with polynomials $`P_x`$. For each $`i`$ the powers $`r_x`$ are bounded below, and each pair $`(r_x,\kappa_x)`$ occurs in finitely many terms. $`L_i`$ has at most $`i`$ derivatives in $`\eta`$, so $`|\nu_x|\le i`$, and $`L_1`$ has no derivative at all, neither in $`s`$ nor in $`\eta`$.

**Solutions.** Fix a level $`b_0`$, to which the operators belong. The series $`F_0,\dots,F_J`$ are a *solution of length* $`J`$ at a level $`b<0`$ if

- (a) the powers of $`t`$ are bounded below, and for each $`j`$ and $`r`$ there is one upper bound for $`k`$ and $`a`$, for all $`\delta`$,
- (b) all coefficients are continuous and in $`H^2`$ with one weight $`e^{w|y|}`$, $`w>0`$,
- (c) $`F_0`$ does not depend on $`s`$, and its coefficients are in $`W_b`$,
- (d) the equation (1) holds for the coefficients of $`t^r\eta^\delta s^{k/2}(\log s)^a`$ with $`j+|\delta|\le J`$, and all $`r,k,a`$,
- (e) $`F_{j;r,0,k,a}(0)=0`$. This is asked for $`\delta=0`$ only.

The equation is
```math
 (\partial_s+h-b)\,F_j=-\sum_{i=1}^jL_iF_{j-i}\qquad\text{with }\partial_s-(b-b_0)\text{ in place of }\partial_s\text{ in }L_i .      \tag{1}
```

> **Theorem.** Let there be a group solution or a single solution at the level $`b`$. There is a nonempty open set $`\mathcal O\subset\mathbb R^3`$ such that for every $`n\in\mathcal O`$ there are orthonormal vectors $`e,f`$ orthogonal to $`n`$ and a function $`A\in W_b`$ with $`A\ne0`$ and $`A(0)=0`$ as follows. For both $`\zeta=e+if`$ and $`\zeta=e-if`$ and for every $`J`$ there are operators $`L_i`$ and a solution $`F_0,\dots,F_J`$ of length $`J`$ at the level $`b=b_0`$ such that
>
> 1. at $`\eta=0`$, with a number $`c\ne0`$ and expanded in descending powers of $`s`$,
>    $`\displaystyle L_1=c\Big((s-t\,\zeta\cdot y)^{-1/2}-\sum_aZ_a(s-t\,\zeta\cdot R_a)^{-1/2}\Big)`$,
> 2. at $`\eta=0`$ the series $`F_0`$ is a Laurent polynomial in $`t`$, and its value at some $`t_0\ne0`$ is a nonzero multiple of $`A`$.

**The idea.** A formal solution has the phase $`e^{\lambda\kappa}`$ with a free number $`\lambda`$. Look at it at the points $`\lambda x`$, where $`x`$ runs over the straight lines $`x=z\,v+a(v)`$, with $`v`$ a unit vector and $`a=\nabla\kappa/D`$. There it is $`e^{\lambda(-Dz+\kappa(v))}\sum_{n\ge0}\lambda^{-n}\Phi_n`$, and each $`\Phi_n`$ is a formal series in $`1/z`$ and $`\log z`$. Its part in $`W_b`$ solves an equation of first order in $`z`$ with algebraic coefficients. The rest follows from the [reduced inverse](one-electron.md#statement). So $`\Phi_n`$ is made from algebraic functions of $`z`$ by integrations, and one can make the same integrations with formal series at the root in place of formal series at infinity. The only question is whether the conditions "the value at the origin is zero" stay true with a fitting choice of the constants. They do:

> **Lemma 1.** Let $`K`$ be a field with a derivation, $`M`$ and $`M'`$ two vector spaces over $`K`$, each with an additive map $`\nabla`$ with $`\nabla(km)=k'm+k\nabla m`$. Let $`\nabla:M'\to M'`$ be onto. Let $`\mu\in M`$, $`\mu\ne0`$, $`\mu'\in M'`$ with $`\nabla\mu=0`$, $`\nabla\mu'=0`$. Then there are a subspace $`U\ni\mu`$ of $`M`$ with $`m\in U\iff\nabla m\in U`$, and a $`K`$-linear $`\varphi:U\to M'`$ with $`\varphi\nabla=\nabla\varphi`$, $`\varphi(\mu)=\mu'`$.

*Proof.* Take a maximal pair $`(U,\varphi)`$ with $`\nabla U\subset U`$ (Zorn, starting with $`K\mu`$). If $`\nabla m\in U`$ and $`m\notin U`$, choose $`m'`$ with $`\nabla m'=\varphi(\nabla m)`$ and put $`\varphi(w+km)=\varphi(w)+km'`$ on $`U\oplus Km`$. This is a larger pair. $`\square`$

Every linear relation with coefficients in $`K`$ between elements of $`U`$ holds for their images. In particular a sum that is zero at infinity is zero at the root.

## 1. The solution near a root

There are $`k`$ tags with the rate $`D`$, and $`X=(x_1,\dots,x_k)`$ has $`N=3k`$ coordinates. For a single solution $`k=1`$, and $`D`$ stands for the rate $`d`$ of the tag. $`X_0`$ is a point of the cone with $`|X_0|=D`$, and all series in $`\eta=(\eta_1,\dots,\eta_N)`$ are formal. Tag $`1`$ is the one whose root is used.

**Taylor series.** A function that is smooth near $`X_0`$ has a Taylor series in $`\eta=X-X_0`$. Sums, products and derivatives are respected. $`\log|X|`$ and $`\lambda`$ stay symbols in the coefficients.

**Coordinates.** $`V=X_0+\eta`$, $`r=|V|`$, $`v=V/r`$, and $`a=\nabla\kappa/D`$ at $`v`$. The square $`x_1\cdot x_1`$ on the line is a polynomial of degree two in $`z`$. It has a root $`z_0(\eta)`$, by Hensel's lemma for a simple root at $`\eta=0`$. The point on the line is $`x=(z_0+Dw)\,v+a`$, so the root is at $`w=0`$ for all $`\eta`$. The direction has one coordinate too many: $`v`$, $`a`$ and $`z_0`$ are annihilated by $`\sum_lV_l\partial_l`$. Since $`v\cdot v=1`$, $`v\cdot a=0`$ and $`\partial_l\kappa=D\,a\cdot\partial_lv`$, the phase $`\mathcal L=-D(z_0+Dw)+\kappa`$ has $`\nabla_x\mathcal L=-Dv`$, and $`Dv\cdot\nabla_x=\partial_w`$.

**The equation in these coordinates.** After division by $`e^{\lambda\mathcal L}`$ it is
```math
 (h-b)\Phi+\lambda^{-1}\partial_w\Phi+\tfrac12\lambda^{-1}D(\nabla\cdot v)\Phi-\tfrac12\lambda^{-2}\Delta\Phi+\sum_{g\ge1}\lambda^{-g}C_g\Phi=0,       \tag{2}
```
with $`C_g`$ the part of degree $`-g`$ of the Coulomb energy of the tags. The derivatives in space are $`\partial_a=\sum_lM^{-1}_{al}(r\,\partial_l+s_l\,\partial_w)`$ with the matrix $`M_{la}=z\,\delta_{la}+r\,\partial_la_a`$ and with $`s_l`$ from the derivatives of $`z_0`$.

**No positive powers of $`\lambda`$ occur.** The change of the phase brings in powers of $`\lambda`$, each with a power of $`1/w`$. Take the least power of $`1/w`$ with a positive power of $`\lambda`$, and there the highest one. This coefficient is an eigenfunction, and the next equation shows that it is zero.

**The field.** All coefficients of the equation are series in $`\eta`$ over the field $`K`$ that is generated by $`w`$ and the inverse roots of $`x_i\cdot x_i`$ and $`(x_i-x_j)\cdot(x_i-x_j)`$ at $`\eta=0`$, inside the Laurent series in $`1/w`$. These squares are polynomials in $`w`$ that are not $`0`$ and not divisible by $`w^2`$. So they have inverse roots among the Laurent series in $`\sigma=\sqrt w`$ too, and there is a homomorphism of $`K`$ to this second field that respects $`d/dw`$.

**Transfer.** By induction on $`n`$ and on the order in $`\eta`$ all coefficients of $`\Phi_n`$ are finite sums $`\sum m\,u(y)`$ with $`m\in U`$. So $`\varphi`$ gives a solution near the root, with coefficients in $`\mathbb C[\log w]((\sigma))`$, and its value at the origin is zero.

**Order of the pole.** $`\Phi_n`$ begins at $`w^{-n}`$ or later. For this the matrix $`M`$ has to be invertible at $`w=0`$, $`\eta=0`$. There it is $`z_0`$ plus a real symmetric matrix, the second derivatives of $`\kappa`$, and $`z_0`$ is not real. In $`\Delta`$ the factor of $`\partial_w^2`$ is $`|\nabla w|^2=O(w)`$, because $`x_1\cdot x_1`$ has a simple zero and $`\nabla(x_1\cdot x_1)=2x_1`$ is a null vector there. $`C_g`$ begins at $`w^{-(2g-1)/2}`$.

**The series.** Put $`w=s/\lambda`$ and collect $`\lambda^{-j/2}`$: a term $`\lambda^{-n}\sigma^k`$ goes to $`F_j`$ with $`j=2n+k\ge0`$. A term $`\lambda^{-g}w^{p/2}\partial_w^q\partial_\eta^\nu`$ of the equation belongs to $`L_i`$ with $`i=2g+p-2q`$. For $`i=1`$ only the leading poles of $`C_g`$ remain. They come from tag $`1`$ and give the operator $`L_1`$ of the theorem with the null vector $`x_1`$ at $`w=0`$.

## 2. All rotations at once

**Rotations.** A rotation of the whole picture leaves $`V`$, $`\kappa`$ and all distances of the tags unchanged. It changes only the coordinates of the tags in the $`C_g`$. At $`w=0`$, $`\eta=0`$ the vector $`x_1`$ is $`\rho(e\pm if)`$ with orthonormal $`e,f`$. The rotation by $`u`$ in their plane is $`t^{-1}B_{-1}+B_0+tB_1`$ with $`t=\tau e^{\mp iu}`$ and a number $`\tau`$, and $`B_{-1}`$, $`B_0`$ annihilate $`e\pm if`$. So the $`L_i`$ are Laurent polynomials in $`t`$ that do not depend on the rotation, and in $`L_1`$ each power of the null vector has the same power of $`t`$.

**All values of $`t`$ at once.** For given constants of integration the system for $`F_0,\dots,F_J`$ has just one solution. The conditions at the origin are linear equations for finitely many constants, with coefficients that are polynomial in $`t`$ after a factor $`t^M`$. Gauss elimination gives: outside a finite set of $`t_0`$ every solution at $`t_0`$ is the value at $`t_0`$ of a solution that is a series in $`t`$, and $`F_0`$ is a Laurent polynomial. The finite sets for all $`J`$, for both roots and for all choices of the signs of the inverse roots are countable together. So one angle $`u`$, as small as we want, serves all.

**The open set of directions.** For every unit vector $`n`$ near $`n_0=e\times f`$ there is a rotation near the identity that takes $`n_0`$ to $`n`$. The formal solutions exist on an open set, so the rotated point is in it, and the steps above give the null vectors $`e'\pm if'`$ in the plane orthogonal to $`n`$.

## 3. A good point

Let $`g_i`$ be the part of $`\nabla\kappa`$ that belongs to tag $`i`$. The proof needs a point $`X_0`$ where $`x_1`$ and $`g_1`$ are independent, and where no other $`z\,x_i+g_i`$ and no $`z(x_i-x_j)+(g_i-g_j)`$ is a null vector for the number $`z`$ for which $`z\,x_1+g_1`$ is one.

**One tag.** $`\kappa`$ depends only on the direction, so $`x_1\cdot g_1=0`$, and $`g_1\ne0`$ is part of the definition of a single solution.

**Two or more tags.** Up to one common factor and one common multiple of $`x_i`$, $`g_i`$ is the force $`T_i`$ on tag $`i`$ from a charge $`Z-1`$ at the origin and from the other tags. Neither changes the condition. The number $`z`$ is not real, and a root $`z`$ of $`(zv+T)^2`$ that is not real has $`|z|^2=|T|^2/|v|^2`$. So it is enough that $`T_1`$ and $`x_1`$ are independent, and
```math
|T_i|^2|x_1|^2\ne|T_1|^2|x_i|^2,\qquad |T_i-T_j|^2|x_1|^2\ne|T_1|^2|x_i-x_j|^2 .
```
Let an open set of configurations be given. Name the closest tag to the origin $`1`$, and move it a bit so that it is closer than all others and not parallel to $`F=\sum_{j\ne1}x_j/|x_j|^3`$. If $`F=0`$, scale one of the other tags first. Now replace $`x_1`$ by $`\theta x_1`$ with $`0<\theta\le1`$. The tags stay apart, because $`|\theta x_1|<|x_j|`$, and the differences of both sides above are analytic functions of $`\theta`$. Choose $`\omega`$ with $`\omega\cdot x_1=0`$ and $`\omega\cdot F\ne0`$. As $`\theta\to0`$, $`\omega\cdot T_1\to\omega\cdot F`$, whatever the charge at the origin is. So $`|T_1|`$ stays away from zero while $`|\theta x_1|\to0`$, and all conditions hold for small $`\theta`$. Hence each of them fails only at isolated $`\theta`$ in $`(0,1]`$, and they hold for some $`\theta`$ as close to $`1`$ as we want. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| Lemma 1 | `Analysis/Transfer` |
| §1, Taylor series | `Analysis/SmoothRing`, `FormalTaylor`, `PhaseRing`, `DecayingFunctions`, `MultipolePolynomial`, `FormalOperators`, `FormalPoint`, `PointSolution`, `PointExpansion` |
| §1, coordinates and equation | `Analysis/SquareRoots`, `DirectionSeries`, `Composition`, `Rays`, `RayOperators`, `RayPhase`, `RayEquation`, `RayGeometry`, `RootPoint` |
| §1, powers of $`\lambda`$ | `Analysis/SeriesSplit`, `SeriesSum`, `FarSolution`, `NegativeOrders`, `GradedEquation` |
| §1, field and transfer | `Analysis/CommonField`, `RootField`, `FirstOrder`, `GradedTransfer`, `LogSeries`, `RootOperators`, `RootTransfer`, `RootSolution` |
| §1, order of the pole | `Analysis/FirstExponent`, `RootRegular`, `RootOrder` |
| §1, the series | `Analysis/LevelForm`, `RootForm`, `TagOrder`, `RootLevel` |
| §2 | `Analysis/Rotations`, `RotatedSolutions`, `Elimination`, `SeriesEquation`, `SeriesFamilies`, `SeriesParameter`, `LevelSolutions`, `Launch` |
| §3 | `Analysis/SimpleRoots`, `GoodDirections`, `SolutionFamilies` |

The definitions are in `Statements/Levels.lean`. The statement is `RootSystems` there, and the proof is `rootSystems` in `Proofs/RootSystems.lean`.
