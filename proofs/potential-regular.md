# The potential is regular

## Statement

Let $`\rho>0`$ be a density of $`N\ge1`$ electrons with the properties shown in [density-regular.md](density-regular.md): it is Lipschitz on compact sets, $`\sqrt\rho\in H^1`$, $`\Delta\rho+4V\rho`$ is bounded on compact sets, and $`\rho`$ is smooth off the nuclei. Let $`v`$, $`\varphi_i`$, $`n_i`$, $`\varepsilon_i`$ and $`\mu`$ be as in [orbital-equations.md](orbital-equations.md), so that the equations (1) and the lower bound (2) of that page hold and
```math
 v\rho=\tfrac14\Delta\rho-\tfrac12\sum_in_i|\nabla\varphi_i|^2+\sum_in_i\varepsilon_i\varphi_i^2 .        \tag{1}
```
Then $`v+V`$ is bounded on compact sets, where $`V(x)=\sum_aZ_a/|x-R_a|`$. Off the nuclei $`v`$ agrees almost everywhere with a smooth function. Every occupied $`\varphi_i`$ is continuous, and one of them has no zero.

## 1. The lowest orbital has no zero

Let $`\varphi`$ be an occupied orbital with the lowest energy $`\varepsilon`$. By the lower bound for the form and Bessel's inequality the form $`Q(a)=\frac12\int|\nabla a|^2+\int(v-\varepsilon)a^2`$ is not negative on bounded $`a\in H^1`$ of compact support. For cutoffs $`\chi_k\to1`$ with $`|\nabla\chi_k|\le C/k`$,
```math
 Q(\chi_k|\varphi|)\le Q(\chi_k\varphi)=\tfrac12\int|\nabla\chi_k|^2\varphi^2\to0 .
```
By the Cauchy–Schwarz inequality for $`Q`$ the function $`|\varphi|`$ solves the equation of $`\varphi`$. On a ball $`v\le C`$, so $`\Delta|\varphi|\le2(C-\varepsilon)|\varphi|`$. So it is enough to show the following.

**A lower bound.** *Let $`g\ge0`$ be a locally integrable function on $`\mathbb R^3`$ that is not zero almost everywhere, and let $`\Delta g\le C_Bg`$ hold in the sense of distributions on every ball $`B`$, with a constant $`C_B\ge0`$. Then $`g`$ has a positive lower bound on every ball.*

*Proof.* Let first $`g`$ be smooth, and let $`m(r)`$ be its average over the sphere of radius $`r`$ about a point of $`B`$. Then $`(r^2m')'\le Cr^2m`$, so $`m(r)\le m(0)+\frac{Cr^2}6\max_{[0,r]}m`$. For small $`r`$ this gives $`m(r)\le2m(0)`$: the average of $`g`$ over a small ball is at most twice the value at the center. Averages over smaller balls carry this over to every $`g`$, for almost every center. So if $`g`$ has a positive integral over every ball about some point, it has a positive lower bound near this point. The set of these points is closed by definition, and by what we have shown it is open. It is not empty, so it is $`\mathbb R^3`$. Cover a given ball by finitely many small ones. $`\square`$

## 2. An equation without the potential

Let $`U=(\sqrt{n_i}\,\varphi_i)_i`$, with values in a Hilbert space, so that $`|U|^2=\rho`$. Put $`u=U/\sqrt\rho`$, so $`|u|=1`$, and $`W=\sum_a|\partial_au|^2`$. The vectors $`e_i`$ belong to the coordinates. Let $`D`$ be the operator $`\mu+\sum_{i\in F}(\varepsilon_i-\mu)|e_i\rangle\langle e_i|`$, where $`F`$ is the finite set of orbitals with occupation two. Then $`DU=(\varepsilon_i\sqrt{n_i}\,\varphi_i)_i`$. The sum of the orbital equations is $`-\frac12\Delta U+vU=DU`$. From $`\langle u,\partial_au\rangle=0`$ and (1),
```math
 v\rho=\tfrac14\Delta\rho-\tfrac12\big(\rho W+|\nabla\sqrt\rho|^2\big)+\rho\langle Du,u\rangle .     \tag{2}
```
Put $`U=\sqrt\rho\,u`$ into the equation and use (2). The potential and $`\Delta\rho`$ drop out:
```math
 -\operatorname{div}(\rho\nabla u)=\rho\,(W-2\langle Du,u\rangle)\,u+2\rho\,Du .                       \tag{3}
```
It holds against functions $`z`$ that are bounded, have compact support and have a gradient in $`L^2`$. From here on only $`|u|=1`$ and (3) are used, and $`\rho`$ only has to be positive and Lipschitz on compact sets.

## 3. The strict inequality

By section 1 one coordinate $`p=\langle e,u\rangle`$, $`|e|\le1`$, satisfies $`m\le|p|\le1`$ on a given ball, with $`m>0`$. Put $`\kappa=m^2`$. For $`f`$ with values in a Hilbert space and support in the ball test (3) with
```math
 z=|f|^2\,\Phi(p)\,e,\qquad \Phi(p)=\frac p{(1+\kappa)p^2-\kappa} .
```
On the ball $`(1+\kappa)p^2-\kappa\ge\kappa^2`$, and $`p\,\Phi(p)\ge1`$ because $`p^2\le1`$. So the term with $`W`$ in (3) gives at least $`\int\rho W|f|^2`$. For the gradient terms put $`w=(1+\kappa)p^2-\kappa`$. Then $`\Phi'(p)=-((1+\kappa)p^2+\kappa)/w^2`$, and completing the square in $`|f||\nabla p|`$ gives
```math
 2|f||\nabla f|\,\frac{|p|}w|\nabla p|+|f|^2\Phi'(p)|\nabla p|^2\le\frac{p^2}{(1+\kappa)p^2+\kappa}|\nabla f|^2
 \le\frac1{1+\kappa}|\nabla f|^2 .
```
The result is
```math
 \int\rho W|f|^2\le\frac1{1+\kappa}\int\rho|\nabla f|^2+C\int\rho|f|^2 .                             \tag{4}
```
The factor of the first integral is less than one. $`\Phi`$ is odd, so the sign of $`p`$ does not matter.

## 4. Second derivatives

Let $`u'`$ and $`\rho'`$ be $`u`$ and $`\rho`$ moved by $`t`$ along a coordinate. They solve (3) with the same $`D`$ and satisfy (4) with the same constants on a smaller ball. Let $`h=u'-u`$, and let $`\eta`$ be a cutoff. Subtract the two equations, tested with $`\eta^2h`$. Since
```math
 \langle h,u'\rangle=\tfrac12|h|^2=-\langle h,u\rangle ,
```
the squares of the gradients enter only as $`\frac12(\rho W+\rho'W')|\eta h|^2`$. By (4) this costs at most $`\theta\int\rho|\nabla(\eta h)|^2`$, up to a small multiple of it and $`C\int|h|^2`$, with $`\theta<1`$. The differences of $`\rho`$ are at most $`C|t|`$, and $`\|h\|\le C|t|`$ in $`L^2`$. So
```math
 \int|\nabla(\eta h)|^2\le Ct^2 .
```
A bounded sequence of difference quotients has a weak limit in $`L^2`$. So all second derivatives of $`u`$ are in $`L^2`$ on compact sets.

## 5. Bounded gradients

Now (3) holds almost everywhere:
```math
 \Delta u=-\frac{\nabla\rho}\rho\cdot\nabla u-Wu+2\langle Du,u\rangle u-2Du .                          \tag{5}
```
$`\nabla\rho`$ is bounded on compact sets, by Rademacher's theorem. With cutoffs $`\zeta`$ and $`\xi`$, $`\xi=1`$ where $`\zeta\ne0`$, and $`T=\sum_a|\partial_au|`$ this gives $`|\Delta(\zeta u)|\le C\,(\xi+\xi T)^2`$. The function $`\xi+\xi T`$ is in $`H^1`$ by section 4. By Hardy's inequality the integrals of $`|\Delta(\zeta u)|/|x-c|^2`$ are bounded uniformly in $`c`$, and these integrals bound the gradient of $`\zeta u`$. So $`\nabla u`$ is bounded on compact sets, also at the nuclei.

**The bound for $`v`$.** By (2)
```math
 v+V=\frac1\rho\Big(\frac{\Delta\rho+4V\rho}4-\tfrac12\big(\rho W+|\nabla\sqrt\rho|^2\big)+\rho\langle Du,u\rangle\Big),
```
and every term is bounded on compact sets.

**The orbitals.** $`\sqrt{n_i}\,\varphi_i=\sqrt\rho\,\langle e_i,u\rangle`$ has a bounded gradient on compact sets, so it is continuous after a change on a null set. By section 1 the absolute value of the orbital with the lowest energy is at least a positive number on every ball. So this orbital has no zero.

## 6. Smoothness off the nuclei

Let $`\Omega`$ be the complement of the nuclei. There $`\rho`$ is smooth, and (5) has the form $`\Delta u=c\cdot\nabla u-Wu+2\langle Du,u\rangle u-2Du`$ with smooth $`c`$. Let $`\mathcal P`$ be the class of all $`f\in L^2`$ for which $`\int|f|^2/|x-c|^2`$ is bounded uniformly in $`c`$. It contains $`H^1`$ by Hardy's inequality. Products with bounded functions stay in it. If $`\Delta w`$ is in $`\mathcal P`$, then $`\nabla w`$ is bounded.

Suppose that the cutoffs of $`\nabla u`$ on $`\Omega`$ have bounded derivatives up to the order $`k`$ and derivatives of the order $`k+1`$ in $`L^2`$. For $`k=0`$ this is section 5. By the product rule the derivatives of $`\Delta u`$ of the order $`k+1`$ are in $`L^2`$. So the derivatives of $`\nabla u`$ of the order $`k+2`$ are in $`L^2`$. Then the derivatives of the order $`k+1`$ are in $`H^1\subset\mathcal P`$, and (5) puts the derivatives of $`\Delta u`$ of the order $`k+1`$ into $`\mathcal P`$. So the derivatives of $`\nabla u`$ of the order $`k+1`$ are bounded. This is the case $`k+1`$.

A function with derivatives of all orders in $`L^2`$ on compact sets is smooth, because the integrals of its cutoffs against waves decay faster than every power. It is enough to do this for the real functions $`W`$ and $`\langle Du,u\rangle`$. By (2) $`v`$ is smooth on $`\Omega`$, up to a null set.

## In Lean

| Section | Files in `lean/MolecularGround` | Uses |
| --- | --- | --- |
| 1 | `Proofs/LowestOrbital` | the lower bound for the form |
| 2 | `Analysis/UnitSolution`, `Proofs/UnitEquation` | (1), the tail of the orbital sums |
| 3 | `Analysis/UnitInequality` | (3) and a lower bound of one coordinate |
| 4 | `Analysis/UnitComparison`, `Analysis/DifferenceQuotients`, `Analysis/SecondDerivatives` | (3), (4) |
| 5 | `Analysis/UnitRegular`, `Analysis/GradientBound`, `Analysis/LocalRepresentatives` | (5), Hardy's inequality |
| 6 | `Analysis/HardyBounded`, `Analysis/HigherDerivatives`, `Analysis/LocalDerivatives`, `Analysis/SmoothSolutions` | (5) with smooth coefficients |

The statement is `PotentialRegular` in `Statements/Potential.lean`, and the theorem is `potentialRegular` in `Proofs/PotentialRegular.lean`.
