# The continuation to complex scales

An eigenvector that decays at the full rate in all electrons together continues to complex scales of all electrons but one, with explicit bounds. This is the part of [Theorem A](complete-escape.md#2-the-continuation) that the page on the [shells](shell-bound.md) does not prove. The notation is that of the [overview](README.md#notation).

> **Theorem.** Let $`\Psi`$ be a localized eigenvector of $`n\ge2`$ electrons with the energy $`E=-\frac12D^2`$, $`D>0`$, such that $`e^{b|X|}\Psi\in L^2`$ for every $`b<D`$. Then Theorem A holds for $`\Psi`$.

**The idea.** Every coordinate of every electron moves on the same curve $`\xi\mapsto\xi-itg(\xi)`$ in $`\mathbb C`$. The function $`g`$ is zero for small $`|\xi|`$, and $`g(\xi)=\xi`$ for larger $`|\xi|`$. Where all coordinates of $`x`$ are large and those of $`y`$ are small, the point on the curve is $`((1-it)x,y)`$. In these coordinates the equation has a diagonal matrix. Section 2 continues $`\Psi`$ along the curve in small steps. In each step the equation is solved only on functions that vanish on many small cubes, because there it is coercive. Section 3 bounds the solution, and section 4 puts the solutions for all sizes and directions together.

The equation holds for each spin. From here on $`\Psi`$ is one component. It is in $`H^1`$, solves $`H_n\Psi=E\Psi`$ and decays at every rate $`b<D`$. $`X`$ has the coordinates $`X_p`$, $`p=1,\dots,3n`$, and $`\partial_p`$ is the derivative in $`X_p`$.

## 1. The curve

**The profile.** *For every $`L\ge4`$ there is a number $`C\ge1`$ and for every $`Y>0`$ a smooth, odd and bounded function $`g`$ on $`\mathbb R`$ with*
```math
 g(\xi)=0\ \text{ for }|\xi|\le Y,\qquad 0\le g'\le C,\qquad|g''|\le\frac CY,\qquad 2\int_0^\xi g\le\xi^2,
```
*and $`g(\xi)=\xi`$, $`2\int_0^\xi g=\xi^2`$ for $`4Y\le|\xi|\le LY`$.*

For $`a>0`$ let $`f_a(\xi)`$ be zero for $`0\le\xi\le\frac a2`$, $`a\xi-\frac12a^2`$ for $`\frac a2\le\xi\le a`$, and $`\frac12\xi^2`$ for $`\xi\ge a`$. This is convex and at most $`\frac12\xi^2`$. Take the mean value of $`f_a`$ over $`a\in[3Y,4Y]`$ with a smooth density that depends on $`a/Y`$ only, up to the factor $`1/Y`$. Its derivative is $`g`$ for $`0\le\xi\le LY`$. Beyond $`LY`$ let $`g'`$ decrease to zero.

**New coordinates.** For a complex number $`z`$ let $`h_z(\xi)=\xi+zg(\xi)`$ and $`\Phi_z(X)=(h_z(X_p))_p`$. For real $`z`$ near zero this is a change of coordinates of $`\mathbb R^{3n}`$. So $`u=\Psi\circ\Phi_z`$ satisfies, with $`h=h_z`$ and $`W_h=W\circ\Phi_z`$,
```math
 \int\sum_p\frac{\partial_pu}{2h'(X_p)^2}\Big(\partial_p\eta-\frac{h''(X_p)}{h'(X_p)}\,\eta\Big)+(W_h-E)\,u\,\eta=0\qquad(\eta\in C_c^\infty(\mathbb R^{3n})).   \tag{1}
```
To see this, use the equation of $`\Psi`$ with the test function whose values in the new coordinates are $`\eta(X)/\prod_ph'(X_p)`$. If $`u\in H^1`$, then (1) also holds for all $`\eta\in H^1`$, by Hardy's inequality and the bound of $`W_h`$ below.

**The Coulomb energy.** Let $`T\ge0`$ and $`\alpha=\arctan(CT)`$, and let $`Y`$ be at least the size of every coordinate of every nucleus. Then $`\Phi_z`$ does not move the nuclei. Let $`z=-it`$ with $`0\le t\le T`$. All values of $`h'`$ lie on the segment $`1-i[0,CT]`$. For $`x,x'\in\mathbb R^3`$ we have $`h(x_k)-h(x_k')=b_k(x_k-x_k')`$, where $`b_k`$ is a mean value of $`h'`$. So $`b_k`$ is on the same segment, and $`e^{i\alpha}b_k^2`$ has its argument in $`[-\alpha,\alpha]`$. Hence
```math
 \operatorname{Re}\Big(e^{i\alpha}\sum_{k=1}^3(h(x_k)-h(x_k'))^2\Big)\ge\cos\alpha\,|x-x'|^2 .                                 \tag{2}
```
If $`z`$ is only close to the segment $`-i[0,T]`$, this holds with the factor $`\frac12\cos\alpha`$. The *inverse distance* on the curve is the power $`-\frac12`$ of the sum in (2). It is holomorphic in $`z`$ and at most $`C_T/|x-x'|`$. Therefore $`W_h`$ is holomorphic in $`z`$, and it is at most $`C_T`$ times the sum of all inverse distances in $`W`$. For $`z=-it`$ the sum in (2) has its argument in $`[-2\alpha,0]`$. So the inverse distance has nonnegative real and imaginary parts.

## 2. The solution on the curve

> **Proposition 1.** *Let $`T\ge0`$, and let $`Y`$ be as in section 1. There are a neighborhood $`O`$ of the segment $`-i[0,T]`$ and functions $`U_z\in H^1`$ for $`z\in O`$ with the following properties.*
>
> 1. *$`e^{b|X|}U_z`$ is holomorphic in $`z`$ with values in $`L^2`$ for every $`b<D`$, and $`U_z=\Psi\circ\Phi_z`$ for real $`z`$ near zero.*
> 2. *$`U_z`$ satisfies (1) for $`h=h_z`$.*
> 3. *$`e^{b|X|}U_z`$ and $`e^{b|X|}\nabla U_z`$ are in $`L^2`$ for every $`b<D`$.*
> 4. *The derivative in $`z`$ is*
> ```math
>  \partial_zU_z=\sum_p\frac{g(X_p)}{1+zg'(X_p)}\,\partial_pU_z .
> ```

The equation (1) alone does not determine $`U_z`$: every multiple of a solution is a solution. So the proof prescribes the values on a set of small cubes and solves the equation outside.

**Small cubes.** Let $`\ell>0`$. For $`m=0,\dots,3n`$ let $`\chi_m`$ be a smooth function on $`\mathbb R`$ with the period $`\ell`$ and $`0\le\chi_m\le1`$. In each period it is zero on an interval whose length is a fixed part of $`\ell`$, and one outside a larger interval. The larger intervals are disjoint for different $`m`$, also after a small enlargement. So each coordinate of $`X`$ is in at most one of them. There are $`3n`$ coordinates and $`3n+1`$ functions. Hence for each $`X`$ there is an $`m`$ with $`\chi_m=1`$ near $`X_p`$ for all $`p`$. Take smooth functions $`\theta_m`$ of $`X`$ with bounded derivatives and $`\sum_m\theta_m=1`$, such that this holds for $`m`$ wherever $`\theta_m\ne0`$.

Let $`\mathcal H_m`$ be the space of all $`v\in H^1`$ with $`v(X)=0`$ for almost all $`X`$ in the set
```math
 N_m=\{X:\ \chi_m(X_p)=0\text{ for all }p\} .
```
There are finitely many translations $`\tau`$ of length at most $`C\ell`$ such that for each $`X`$ one of the points $`X+\tau`$ is in $`N_m`$. Their number does not depend on $`\ell`$. Since $`\|v(\cdot+\tau)-v\|\le|\tau|\,\|\nabla v\|`$,
```math
 \|v\|\le C\ell\,\|\nabla v\|\qquad(v\in\mathcal H_m).                                                                        \tag{3}
```

**A coercive form.** Let $`F=b\,(1+|X|^2)^{1/2}`$ with $`b<D`$. The equation (1) for $`u=e^{-F}v`$ and the test functions $`e^F\eta`$ has the form
```math
 \mathfrak a_h(v,\eta)=\int\sum_p\frac{\partial_pv-F_pv}{2h'(X_p)^2}\Big(\partial_p\eta+F_p\eta-\frac{h''(X_p)}{h'(X_p)}\,\eta\Big)+(W_h-E)\,v\,\eta,\qquad F_p=\partial_pF .
```
For $`h=h_z`$ and $`z`$ near $`-i[0,T]`$ we have $`\operatorname{Re}(e^{-i\alpha}h'^{-2})\ge c_T>0`$. Every other term contains $`v`$ or $`\eta`$ without a derivative. Its coefficients are bounded, or at most $`C_T`$ times an inverse distance, and Hardy's inequality applies. So by (3), for a small $`\ell`$,
```math
 \operatorname{Re}\big(e^{-i\alpha}\mathfrak a_h(v,\bar v)\big)\ge\tfrac12c_T\,\|\nabla v\|^2\qquad(v\in\mathcal H_m).            \tag{4}
```
Now fix $`\ell`$. Let $`h_{z,\zeta}(\xi)=\xi+(z+\zeta\chi_m(\xi))g(\xi)`$ with a second complex number $`\zeta`$. There is $`r_1>0`$ such that (4) holds, with $`\frac14c_T`$, for all these $`h`$ with $`|\zeta|<r_1`$ and $`z`$ near $`-i[0,T]`$: the first two derivatives of $`h`$ change little. The number $`r_1`$ depends on $`g`$ and $`\ell`$. It is the same for all $`b<D`$ and all $`z`$.

**The local problems.** Let $`O'`$ be an open convex set that contains the segment $`-i[0,a]`$, and suppose that $`U_z`$ is known for $`z\in O'`$. For $`z\in O'`$ and $`|\zeta|<r_1`$ let $`U^m_{z,\zeta}`$ be the function with
```math
 e^F(U^m_{z,\zeta}-U_z)\in\mathcal H_m,\qquad \mathfrak a_h(e^FU^m_{z,\zeta},\eta)=0\ \text{ for }\eta\in\mathcal H_m,\ h=h_{z,\zeta}.
```
By (4) it exists, it is unique, and it is holomorphic in $`z`$ and in $`\zeta`$.

**Lemma 2.** *If $`z`$ and $`z+\zeta`$ are in $`O'`$ and $`|\zeta|<r_1`$, then $`U^m_{z,\zeta}=U_{z+\zeta}`$ at all $`X`$ with $`\chi_m(X_p)=1`$ for all $`p`$.*

*Proof.* Let $`z`$ and $`\zeta`$ be real and small. In the coordinates $`h_{z,\zeta}`$ the function $`\Psi`$ solves the equation. On $`N_m`$ these are the coordinates $`h_z`$, and there it is $`U_z`$. So it is $`U^m_{z,\zeta}`$, by uniqueness. At the points $`X`$ of the lemma the coordinates are $`h_{z+\zeta}`$, and there it is $`U_{z+\zeta}`$.

Now keep $`\zeta`$ real and small. Both sides are holomorphic in $`z`$ on the convex set $`O'\cap(O'-\zeta)`$, and they agree for small real $`z`$. So they agree on this set. Then fix $`z\in O'`$. Both sides are holomorphic in $`\zeta`$ on a convex set that contains zero, and they agree for small real $`\zeta`$. So they agree on this set as well. $`\square`$

**One step.** Let $`z_0=-ia`$. For $`|\zeta|<r_1`$ put
```math
 U_{z_0+\zeta}=\sum_m\theta_mU^m_{z_0,\zeta} .
```
This is holomorphic in $`\zeta`$, and by Lemma 2 it is the known function if $`z_0+\zeta\in O'`$. So $`U_z`$ is now known on a neighborhood of the segment up to $`-i(a+\frac12r_1)`$. The first step starts at $`z_0=0`$ with $`U_0=\Psi`$ and uses only real $`z`$ and $`\zeta`$ in Lemma 2. Finitely many steps reach $`-iT`$, because $`r_1`$ is the same in each.

**The properties.** The family was constructed for one $`b<D`$. The families for two rates agree for small real $`z`$ and are holomorphic, so they are one family on the same set $`O`$. This is part 3. For a fixed $`\eta`$ the left side of (1) for $`U_z`$ is holomorphic in $`z`$. It is zero for small real $`z`$, so it is zero on $`O`$. This is part 2. The formula in part 4 holds for small real $`z`$ by the chain rule. Tested against a fixed function, both sides are holomorphic, so it holds on $`O`$. $`\square`$

## 3. The energy estimate

Let
```math
 M(X)=\Big(1+2\sum_p\int_0^{X_p}g\Big)^{1/2},\qquad v_t=U_{-it} .
```
Then $`1\le M\le1+|X|`$ and $`\partial_pM=g(X_p)/M`$. From $`0\le g'\le C`$ follows $`g(\xi)^2\le2C\int_0^\xi g`$. So $`|\nabla M|`$ is bounded and $`|g(X_p)|\le CM`$.

> **Proposition 3.** *There is $`P\ge1`$, which depends only on the molecule, $`n`$, $`D`$ and the number $`C`$ of the profile, such that for $`T\ge0`$, $`Y\ge P(1+T)^P`$, $`0<\delta<\frac D8`$ and $`0\le t\le T`$ the following holds:*
> ```math
>  \int e^{2(D-\delta-P(1+T)^Pt/Y)M}|v_t|^2\le e^{P(1+T)^P}\int e^{2(D-\delta)M}|\Psi|^2 .
> ```

In this section $`K`$ is a number of the form $`P(1+T)^P`$ that may grow from line to line. It does not depend on $`Y`$, $`\delta`$, $`t`$ or the size of $`g`$.

**The parts of the Coulomb energy.** On the curve
```math
 W_h=W_0+W_1+W_2,\qquad |W_0|\le K\sum_{j,a}\frac1{|x_j-R_a|},\qquad|W_1|\le\frac KY,\qquad\operatorname{Re}W_2\ge0,\ \operatorname{Im}W_2\ge0,
```
and $`W_0`$ is real. Here $`W_2`$ is the repulsion, by the end of section 1. An electron with all coordinates in $`[-Y,Y]`$ does not move. Its attraction is real and goes into $`W_0`$. Every other electron has the distance at least $`\frac12Y`$ from all nuclei if $`Y`$ is large, and by (2) its attraction goes into $`W_1`$.

**The weight.** Let $`F=\varrho M`$ with $`\varrho=D-\delta-K_0t/Y`$. The number $`K_0`$ of the form $`P(1+T)^P`$ is chosen at the end, and $`Y\ge8K_0T/D`$. So $`\frac D2\le\varrho\le D`$. Put
```math
 w=e^Fv_t,\qquad B=1+\frac MY,\qquad a_p=tg'(X_p),\qquad k_p=\frac1{(1-ia_p)^2},\qquad d_p=\frac{-itg''(X_p)}{1-ia_p} .
```
Then $`|d_p|\le K/Y`$. As $`\varrho<D`$, all integrals below are finite, and (1) holds for the test functions that are used.

**The gradient.** *We have $`\int B|\nabla w|^2\le K\int B|w|^2`$.* Take $`\eta=Be^{2F}\bar v_t`$ in (1), multiply by $`e^{-i\alpha}`$ and take the real part. The argument of $`k_p`$ is in $`[0,2\alpha]`$, so $`\operatorname{Re}(e^{-i\alpha}k_p)\ge1/K`$. The argument of $`W_2`$ is in $`[0,\frac\pi2]`$ and $`0\le\alpha<\frac\pi2`$, so $`\operatorname{Re}(e^{-i\alpha}W_2)\ge0`$. Hardy's inequality for $`\sqrt B\,w`$ controls $`W_0`$. All other terms have bounded coefficients.

**The imaginary part.** Take $`\eta=me^{2F}\bar v_t`$ with $`m=M/\varrho`$. Then $`m\,\partial_pF=g(X_p)`$. Write $`g`$ for $`g(X_p)`$, $`w_p=\partial_pw`$ and $`F_p=\partial_pF`$. The imaginary part of (1) is
```math
 0=\int\sum_p\operatorname{Im}\Big(\frac{k_p}2\big(m(\bar w_p+F_p\bar w)+(\partial_pm-d_pm)\bar w\big)(w_p-F_pw)\Big)+m\operatorname{Im}W_h\,|w|^2 .
```
We have $`|\partial_pm-d_pm|\le KB`$ and $`m\operatorname{Im}W_h\ge-KB`$. With the bound of the gradient this gives
```math
 \int\sum_p\Big(\frac m2\operatorname{Im}k_p\,\big(|w_p|^2-F_p^2|w|^2\big)+g\operatorname{Re}k_p\operatorname{Im}(\bar ww_p)\Big)\le K\int B|w|^2 .   \tag{5}
```

**The derivative in $`t`$.** By part 4 of Proposition 1, $`\partial_tv_t=\sum_pV_p\,\partial_pv_t`$ with $`V_p=-ig/(1-ia_p)`$. So
```math
 \frac12\frac d{dt}\int|w|^2=\int\partial_tF\,|w|^2+\int\sum_p\operatorname{Re}\big(\bar wV_p(w_p-F_pw)\big) .                 \tag{6}
```
For each $`p`$ there is the identity
```math
 \frac m2\operatorname{Im}k_p\big(|w_p|^2-F_p^2|w|^2\big)+g\operatorname{Re}k_p\operatorname{Im}(\bar ww_p)-\operatorname{Re}\big(\bar wV_p(w_p-F_pw)\big)
 =\frac m2\operatorname{Im}k_p\,|w_p-ia_pF_pw|^2-\operatorname{Re}V_p\operatorname{Re}(\bar ww_p) .
```
To check it, use $`mF_p=g`$ and
```math
 \operatorname{Re}k_p=\frac{1-a_p^2}{(1+a_p^2)^2},\qquad\operatorname{Im}k_p=\frac{2a_p}{(1+a_p^2)^2},\qquad V_p=g\,\frac{a_p-i}{1+a_p^2} .
```
As $`a_p\ge0`$, the first term on the right side is nonnegative. The integral of the last term is $`\frac12\int\partial_p(\operatorname{Re}V_p)|w|^2`$, and
```math
 |\partial_p\operatorname{Re}V_p|\le g'(X_p)+|g(X_p)|\,t\,|g''(X_p)|\le KB .
```
So (5) and (6) give
```math
 \frac12\frac d{dt}\int|w|^2\le\int\Big(\partial_tF+K_1\Big(1+\frac MY\Big)\Big)|w|^2 .
```
Here $`K_1`$ does not depend on $`K_0`$, because only $`\frac D2\le\varrho\le D`$ was used. Choose $`K_0=K_1`$. Then $`\partial_tF=-K_1M/Y`$, the derivative of $`\int|w|^2`$ is at most $`2K_1\int|w|^2`$, and an integration in $`t`$ proves the proposition. $`\square`$

## 4. All sizes and directions

As in Theorem A let $`X=(x,y)`$, where $`y`$ is the position of one electron. Put $`r=|x|`$ and $`s=|y|`$, and let $`c_0>0`$.

**Coordinates for every direction.** *There are finitely many isometries $`\mathsf T`$ of $`\mathbb R^3`$ and $`c'>0`$ such that for each $`x\ne0`$ with $`|x_i|\ge c_0r`$ for all $`i`$ one of them satisfies $`|(\mathsf Tx_i)_k|>c'r`$ for all $`i`$ and $`k`$.* For $`v\ne0`$ in $`\mathbb R^3`$ the reflection $`x_i\mapsto x_i-2(v\cdot x_i)v/|v|^2`$ has coordinates that are, up to the factor $`|v|^{-2}`$, polynomials in $`v`$. They are not the zero polynomial if $`x_i\ne0`$. So for each $`x`$ some $`v`$ makes all of them nonzero, and by compactness finitely many $`v`$ are enough for $`r=1`$.

**One piece.** Let $`\mathsf T`$ be one of these isometries and $`L=17/c'`$, and let $`P`$ be the largest of the numbers in Proposition 3 for these isometries. Let $`Y`$ and $`N`$ be whole numbers with $`Y\ge P(1+N)^P`$ and $`Y\ge|R_a|`$ for all $`a`$. Use sections 1 to 3 with $`T=N`$ for the molecule with the nuclei $`\mathsf TR_a`$ and the function $`\Psi(\mathsf T^{-1}\cdot)`$. Let $`A`$ be the open set of all $`X`$ with
```math
 |(\mathsf Ty)_k|<Y,\qquad4Y<|(\mathsf Tx_i)_k|<LY\qquad\text{for all }i,k .
```
At these points $`g`$ is zero in the coordinates of $`\mathsf Ty`$ and the identity in those of $`\mathsf Tx_i`$. So $`V_\kappa(X)=U_{\kappa-1}(\mathsf TX)`$ has the following properties on $`A`$.

- It is $`\Psi(\kappa x,y)`$ for real $`\kappa`$ near one, and it is holomorphic in $`\kappa`$ near the segment $`1-i[0,N]`$.
- For $`\kappa=1-it`$ it satisfies the equation in Theorem A, where $`W_t(X)`$ is the Coulomb energy at $`((1-it)x,y)`$.
- The weight is $`M=(1+r^2)^{1/2}`$.

For negative $`t`$ use the same for the solution $`\bar\Psi`$. If $`V'_\kappa`$ belongs to $`\bar\Psi`$, then $`\overline{V'_{\bar\kappa}}`$ is a piece for $`\Psi`$ near $`1+i[0,N]`$.

**One function.** Let $`V`$ and $`V'`$ be two pieces with the sets $`A`$ and $`A'`$. The integrals of $`V_\kappa`$ and $`V'_\kappa`$ against a function in $`L^2`$ that is zero off $`A\cap A'`$ are holomorphic in $`\kappa`$ on a common convex neighborhood of one, and they agree for real $`\kappa`$ near one. So $`V_\kappa=V'_\kappa`$ almost everywhere on $`A\cap A'`$, for all $`\kappa`$ for which both are defined. There are countably many pieces. So they are parts of one function, and $`u_t=V_{1-it}`$ is defined on the union of the sets $`A`$ of all pieces with $`N\ge|t|`$. Clearly $`u_0=\Psi`$.

**The region is covered.** Let $`X\in G_t`$ with $`\varrho\le r\le2\varrho`$. Let $`N`$ be the least whole number with $`N\ge|t|`$. As $`2\varrho\ge C_0(1+|t|)^{C_0}`$, for a large $`C_0`$ there is a whole number $`Y`$ with
```math
 \tfrac18c'\varrho\le Y\le\tfrac14c'\varrho,\qquad Y\ge P(1+N)^P,\qquad Y\ge|R_a|\ \text{ for all }a .
```
Then $`s<r/C_0\le Y`$. Choose $`\mathsf T`$ for the direction of $`x`$. Then $`4Y\le c'r<|(\mathsf Tx_i)_k|\le2\varrho\le16Y/c'<LY`$. So $`X\in A`$. For given $`t`$ and $`\varrho`$ the numbers $`N`$ and $`Y`$ are the same for all these $`X`$. Only $`\mathsf T`$ depends on $`X`$.

**Part 1 of Theorem A.** The second bound is the theorem on [shells](shell-bound.md). It gives, by a sum over the shells $`2^k\le|X|\le2^{k+1}`$,
```math
 \int e^{2(D-\delta)|X|}|\Psi|^2\le e^{C\delta^{-1/2}}\qquad(0<\delta\le1),                                                    \tag{7}
```
because $`C\tau^{1/3}-\delta\tau\le C\delta^{-1/2}`$ for $`\tau>0`$. For the first bound take $`N`$, $`Y`$ and one of the finitely many pieces as above, and $`\delta=c\varrho^{-2/3}`$ with a small $`c`$. On $`A`$ with $`\varrho\le r\le2\varrho`$ we have $`r\le M\le3\varrho`$. So with $`K=P(1+N)^P`$
```math
 Dr\le\Big(D-\delta-\frac{K|t|}Y\Big)M+3\varrho\Big(\delta+\frac{K|t|}Y\Big)\le\Big(D-\delta-\frac{K|t|}Y\Big)M+C\varrho^{1/3}+C(1+|t|)^C .
```
Proposition 3, $`M\le1+|X|`$ and (7) then bound the integral of $`e^{2Dr}|u_t|^2`$ over this part of $`A`$ by $`e^{C\varrho^{1/3}+C(1+|t|)^C}`$.

**Part 2.** The equation holds on each set $`A`$. These sets are open and cover $`G_t`$, so it holds in $`G_t`$. The attraction of the electron at $`y`$ is $`Z/s`$ up to $`C/s^2`$. The square of every other distance in $`W((1-it)x,y)`$ is $`(1-it)^2|x_i-x_k|^2`$, or it differs from $`(1-it)^2|x_i|^2`$ by at most $`C|1-it|\,r(1+s)`$. In $`G_t`$ its absolute value is at least $`cr^2`$ for a large $`C_0`$. So these terms contribute at most $`C/r`$.

**Part 3.** Let $`V`$ be a piece with the set $`A`$. For real $`\lambda`$ near one
```math
 V_\kappa(\lambda x,y)=V_{\lambda\kappa}(x,y)\qquad\text{if }(x,y)\text{ and }(\lambda x,y)\text{ are in }A .
```
This is clear for real $`\kappa`$ near one, and both sides are holomorphic in $`\kappa`$. Let $`\lambda_0=\operatorname{Re}\kappa_0`$. For $`\kappa`$ near $`\kappa_0`$ it follows that
```math
 \Psi(\kappa x,y)=V_{\kappa/\operatorname{Re}\kappa}(\operatorname{Re}\kappa\,x,y)=V_{\kappa/\lambda_0}(\lambda_0x,y)
```
for all $`(x,y)`$ with $`(\lambda_0x,y)`$ in a compact part of $`A`$. The right side is holomorphic in $`\kappa`$ in the sense of integrals against fixed functions. A compact set is covered by finitely many such parts. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/SlopeProfile`, `CoordinateChange`, `CurveSlopes`, `CurveCoulomb` |
| §2, small cubes and the form | `Analysis/SmallCubes`, `Jets`, `WeightedForm`, `CurveOperator` |
| §2, the steps | `Analysis/BoundedMultipliers`, `CoerciveProblem`, `ContinuationSteps`, `StretchedSolution`, `CurveProblem` |
| §2, the properties | `Analysis/CurveFields`, `CurveEquation`, `CurveTransport`, `Proofs/CurveContinuation` |
| §3, test functions and the parts of the Coulomb energy | `Analysis/CurveTests`, `CurveSplit` |
| §3, the weight and the gradient | `Analysis/SlopeRadius`, `CurveNumbers`, `CurveWeight`, `CurveGradient` |
| §3, the imaginary part and the derivative in $`t`$ | `Analysis/CurveFlux`, `Proofs/CurveEnergy` |
| §4, the pieces | `Analysis/GoodFrames`, `CurvePieces` |
| §4, one function | `Analysis/ScaleFamily`, `LocalTests`, `FastPieces` |
| §4, the parts of Theorem A | `Analysis/ShellSum`, `FastEnergy`, `Proofs/FastContinuation` |

Propositions 1 and 3 are `CurveContinuation` and `CurveEnergyBound` in `Analysis/CurveFamily.lean`, with the proofs `curveContinuation` and `curveEnergyBound`. The theorem is `FastContinuation` in `Statements/Continuation.lean`, with the proof `fastContinuation`.
