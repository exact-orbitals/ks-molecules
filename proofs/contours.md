# One electron on a complex contour

The next page shows that a condition at all levels of one electron says something about positive energies too. For this the resolvent of $`h`$ is continued around the energy zero. The tool is a change of the radial variable to a curve in the complex plane. This page collects what is needed: an estimate near infinity, the independence of the curve, and the way from one curve to another. The notation is that of the [overview](README.md#notation). The electron is at $`x\in\mathbb R^3`$, and $`U=-V`$ is its potential energy, so $`h=-\frac12\Delta+U`$.

## 1. The operator on a contour

Products of functions are bilinear on this page, without complex conjugation. Write $`x=r\omega`$, $`\omega\in S^2`$, and use *reduced* functions $`v=ru`$. On them
```math
h=-\tfrac12\partial_r^2+\tfrac{1}{2r^2}\Lambda+U(r\omega),\qquad \Lambda=-\Delta_{S^2},\quad v(0)=0.
```
Let $`Z=\sum_aZ_a>0`$ and $`R_*=4\max_a|R_a|+1`$. For complex $`r`$ with $`|r|\ge R_*`$ the function $`U(r\omega)`$ is holomorphic in $`r`$, and $`|U(r\omega)+Z/r|\le C|r|^{-2}`$.

**Contours.** Fix $`0<\delta<\pi/16`$. A contour is $`q(\rho)=\rho e^{i\theta(\rho)}`$ with $`\theta`$ smooth,
```math
0\le\theta(\rho)\le\tfrac\pi2+\delta ,
```
$`\theta=0`$ for $`\rho\le R_0`$, and $`\theta=\theta_\infty`$ for large $`\rho`$. It need not be monotone. Because of the bound, two contours that have the same value at $`\rho`$ have the same angle there. This matters: solutions have logarithms at the Coulomb singularities, so a solution that is continued by a full turn around the nuclei need not return to itself. The operator $`h_q`$ acts on functions of $`(\rho,\omega)`$ by $`r=q(\rho)`$. Its symmetric bilinear form at energy $`E`$ is
```math
a_q^E(w,v)=\iint\Big\{\tfrac{1}{2q'}\partial_\rho w\,\partial_\rho v+q'\Big[\tfrac{1}{2q^2}\nabla_\omega w\cdot\nabla_\omega v+(U(q\omega)-E)wv\Big]\Big\}\,d\omega\,d\rho ,
```
and $`(h_q-E)v=s`$ means $`a^E_q(w,v)=\iint w\,s\,q'`$ for all $`w`$. Note $`q'=e^{i\theta}(1+i\rho\theta')`$. Norm:
```math
\|v\|_X^2=\iint |\partial_\rho v|^2+\rho^{-2}|\nabla_\omega v|^2+\rho^{-1}|v|^2+|E||v|^2 .
```

**Fixed constants.** $`0<\theta_1<\delta/3`$, $`\eta=\theta_1/4`$, and $`R_0\ge K_1R_*`$, where $`K_1>1`$ is the number in Lemma 5 below. A contour is **admissible** if

1. $`\theta`$ increases from $`0`$ to $`\theta_1`$ on $`[R_0,2R_0]`$ by a fixed profile with $`0\le\rho\theta'\le2\theta_1`$, and $`\theta=\theta_1`$ on $`[2R_0,R_1]`$,
2. $`0\le\rho\theta'\le\eta`$ for $`\rho\ge R_1`$.

All admissible contours agree on $`B=\{\rho<R_1\}`$. The radius $`R_1=R_1(R_0,\eta)`$ is chosen in Lemma 1. Condition **(P)** for $`(q,E)`$: for each $`\rho\ge R_1`$ either $`2\theta(\rho)+\arg E\in[\theta_1,\pi-\theta_1]`$ or $`|E|\rho\le\varepsilon_1`$. Here $`\arg E`$ is a real number, not a class modulo $`2\pi`$. It records the sheet.

## 2. The basic estimate

**Lemma 1 (the basic estimate).** *There are $`R_1,\varepsilon_0,\varepsilon_1,C`$, depending only on $`U,R_0,\eta`$, such that for every admissible $`q`$, every $`E\ne0`$ with $`|E|\le1`$ and (P), and every bounded weight $`m=e^\mu`$ with $`\mu=0`$ on $`B`$ and $`|\mu'|\le\varepsilon_0\rho^{-1/2}`$: if $`v\in X`$ and $`(h_q-E)v=s`$, then*
```math
\|mv\|_X\le C\big(\|m\rho^{1/2}s\|_{L^2}+\|v\|_{L^2(B)}\big).
```

*Proof.* Let $`\tilde v=mv`$, $`\tau=\rho\theta'`$. Test with $`w=e^{i\theta-i\beta(\rho)}m^2\bar v`$, where $`\beta=0`$ for $`\rho\le2R_0`$, $`\beta=-\frac\pi2+2\eta`$ for $`\rho\ge R_1`$, monotone between. Since $`e^{i\theta}/q'=(1+i\tau)^{-1}`$ and $`q'e^{i\theta}/q^2=(1+i\tau)\rho^{-2}`$, the form is the integral of $`e^{-i\beta}`$ times
```math
\frac{|\partial_\rho\tilde v|^2}{2(1+i\tau)}+\frac{(1+i\tau)|\nabla_\omega\tilde v|^2}{2\rho^2}+(1+i\tau)e^{2i\theta}(U-E)|\tilde v|^2
```
plus terms bounded by $`(|\mu'|+\theta'+|\beta'|)|\tilde v||\partial_\rho\tilde v|+(\mu'^2+\theta'|\mu'|+|\beta'\mu'|)|\tilde v|^2`$.

*Region $`\rho\ge R_1`$.* Here $`0\le\tau\le\eta`$ and $`\theta_1=4\eta\le\theta\le\pi/2+\delta`$. Relative to $`e^{i\beta}`$ the arguments of the main coefficients are:

| Term | Coefficient | Argument minus $`\beta`$ lies in |
| --- | --- | --- |
| radial | $`(1+i\tau)^{-1}`$ | $`[\frac\pi2-3\eta,\frac\pi2-2\eta]`$ |
| angular | $`1+i\tau`$ | $`[\frac\pi2-2\eta,\frac\pi2-\eta]`$ |
| attraction | $`-(1+i\tau)e^{i\theta}Z/\rho`$ | $`[-\frac\pi2+2\eta,\delta-\eta]`$ |
| energy, if $`2\theta+\arg E\in[4\eta,\pi-4\eta]`$ | $`-(1+i\tau)e^{2i\theta}E`$ | $`[-\frac\pi2+2\eta,\frac\pi2-5\eta]`$ |

So the real part of each is at least $`\sin\eta`$ times its modulus. Where the phase condition fails, $`|E||\tilde v|^2\le\varepsilon_1|\tilde v|^2/\rho`$. The remaining terms are at most $`C(\varepsilon_0+\varepsilon_1+R_1^{-1/2})(|\partial_\rho\tilde v|^2+|\tilde v|^2/\rho)`$, because $`\theta'\le\eta/\rho`$ and $`|U+Z/q|\le C\rho^{-2}`$. They are absorbed for small $`\varepsilon_0,\varepsilon_1`$ and large $`R_1`$.

*Region $`\rho<R_1`$.* For $`\rho\le2R_0`$ we have $`\beta=0`$ and $`0\le\tau\le8\eta<\pi/4`$, so the real part of each of the first two coefficients is at least $`\frac12`$. On $`[2R_0,R_1]`$ we have $`\tau=0`$ and $`-\beta\in[0,\frac\pi2-2\eta]`$, so their real part is at least $`\sin2\eta`$. The potential is form bounded with bound zero (Hardy), and all other terms are bounded by $`\epsilon|\partial_\rho\tilde v|^2+C_\epsilon|\tilde v|^2`$. This leaves $`-C\|v\|^2_{L^2(B)}`$.

Together $`c\|\tilde v\|_X^2\le|\iint ws q'|+C\|v\|^2_{L^2(B)}`$, and $`|\iint wsq'|\le C\|\rho^{-1/2}\tilde v\|\,\|m\rho^{1/2}s\|`$. $`\square`$

**Two consequences.** *Unbounded weights.* The weights $`e^{\mu}`$ with the same bound for $`\mu'`$ are allowed when the right side is finite: truncate $`\mu`$ and pass to the limit. With $`\mu=\varepsilon_0(\sqrt\rho-\sqrt{R_1})_+`$ this gives the estimate for $`m=e^{\varepsilon_0\sqrt\rho}`$ too, since the two weights differ by a bounded factor. *Index.* For $`E\ne0`$ with (P), $`h_q-E`$ is Fredholm of index zero from $`X`$ to its dual, since the form is coercive after adding a multiple of $`1_B`$, which is compact.

## 3. Another contour

In this section the contours need not be admissible. An energy $`E\ne0`$ comes with a fixed real number $`\arg E`$. $`W(q)`$ is the set of energies with $`0<2\theta_\infty+\arg E<\pi`$.

**Coercive estimate.** *For $`E\in W(q)`$ the form $`a_q^E`$ is coercive on $`X`$ up to a compact term. So $`h_q-E`$ is Fredholm of index zero from $`X`$ to its dual. Both persist for small complex changes of $`E`$ and of the parameter $`z`$ in $`q_z=\rho e^{iz\theta}`$.*

*Proof.* Put $`\tau=\rho\theta'`$ and test with $`w=e^{i\theta-i\beta(\rho)}\bar v`$, as in Lemma 1. Apart from $`e^{-i\beta}`$, the radial, angular and energy terms have the coefficients $`(1+i\tau)^{-1}`$, $`1+i\tau`$ and $`-(1+i\tau)e^{2i\theta}E`$. The first two have positive real part for all real $`\tau`$. Take $`\beta=0`$ until $`\theta`$ is constant. From there on $`\tau=0`$. Let $`\beta`$ decrease to $`\beta_\infty=\frac12(2\theta_\infty+\arg E-\pi)\in(-\frac\pi2,0)`$. The energy coefficient has the argument $`2\beta_\infty`$ there. So after the factor $`e^{-i\beta}`$ the kinetic terms have arguments in $`[0,-\beta_\infty]`$ and, far out, the energy term has the argument $`\beta_\infty`$. All real parts are positive. The terms with $`\theta'`$ and $`\beta'`$ live on a bounded set and are at most $`\epsilon|\partial_\rho v|^2+C_\epsilon|v|^2`$. The potential is form bounded with bound zero on bounded sets (Hardy) and at most $`C/\rho`$ far out, where $`|E||v|^2`$ absorbs it. Hence, for some $`R`$,
```math
\operatorname{Re}a_q^E(e^{i\theta-i\beta}\bar v,v)\ge c\|v\|_X^2-C\|v\|^2_{L^2(\rho<R)} .
```
Multiplication by $`e^{i\theta-i\beta}`$ is an isomorphism of $`X`$, and $`X\to L^2(\rho<R)`$ is compact. This gives index zero. The form depends continuously on $`(z,E)`$ in the norm of bounded forms on $`X`$, with $`|E|`$ in the norm fixed, so the estimate persists. $`\square`$

**Test sources.** $`\mathcal G`$ is the span of

1. all $`s\in L^2`$ supported in $`\{\rho<R_0\}`$, the same function for every contour,
2. $`s=1_{\{\rho\ge R_0\}}Y(\omega)\,r^{-m}`$, $`Y\in L^2(S^2)`$, $`m\ge1`$. On the contour $`q`$ this is $`s_q=1_{\{\rho\ge R_0\}}Y\rho^{-m}e^{-im\theta}`$.

**Lemma 2 (moments).** Let $`q_0,q_1`$ be two contours and $`w_0,w_1\in L^2((R_0,\infty))`$ with
```math
\int_{R_0}^\infty w_0\,q_0^{-m}\,d\rho=\int_{R_0}^\infty w_1\,q_1^{-m}\,d\rho\qquad\text{for all }m\ge1 .
```
Then $`w_0=w_1`$ almost everywhere on $`\{\rho>R_0:q_0(\rho)=q_1(\rho)\}`$.

*Proof.* Put $`C(\zeta)=\int\frac{w_0}{q_0-\zeta}d\rho-\int\frac{w_1}{q_1-\zeta}d\rho`$. It is holomorphic off the two curves. For $`|\zeta|<R_0`$ it is a power series in $`\zeta`$. Its coefficients are the differences of the moments, so it is zero there. Let $`\Omega`$ be the union of this disc and of all $`\rho e^{i\varphi}`$ with $`\rho\ge R_0`$ and $`\max_i\theta_i(\rho)<\varphi<\min_i\theta_i(\rho)+2\pi`$, taken as an open set. It is connected: turn to the middle angle and go inward. So $`C=0`$ on $`\Omega`$.

Let $`q_0(\rho_0)=q_1(\rho_0)`$. The circle $`|\zeta|=\rho_0`$ meets the curves only in this point, and the rest of it lies in $`\Omega`$. Hence $`\oint C\,d\zeta=0`$. The kernel is integrable over the circle with a value at most $`C(1+|\log|\rho-\rho_0||)`$ near $`\rho_0`$ and $`C/\rho`$ far away, which is in $`L^2(d\rho)`$. So Fubini applies. As $`\oint\frac{d\zeta}{q-\zeta}`$ is $`-2\pi i`$ for $`|q|<\rho_0`$ and $`0`$ for $`|q|>\rho_0`$, this gives
```math
H(\rho_0)=\int_{R_0}^{\rho_0}(w_0-w_1)\,d\rho=0 .
```
$`H'=w_0-w_1`$ almost everywhere. Almost every point of the common set is an accumulation point of it, and there $`H'=0`$. $`\square`$

**Density.** With $`q_0=q_1`$ and $`w_1=0`$ this says that on each contour the functions $`s_q`$, $`s\in\mathcal G`$, are dense in $`L^2`$. Apply it to $`w_0=\int_{S^2}Yv\,q'd\omega`$. They are then dense in $`X^\ast`$ too.

Let $`\mathcal G_3\subset\mathcal G`$ be the span of the first functions and of the second ones with $`m\ge3`$. *If $`v`$ is a function with $`\rho^{-1/2}v\in L^2`$, $`v\in L^2(\rho<R_0)`$ and $`\iint s_q\,v\,q'=0`$ for all $`s\in\mathcal G_3`$, then $`v=0`$.* For $`\rho<R_0`$ this is clear. For $`\rho\ge R_0`$ the function $`v/q^2`$ is in $`L^2`$, and its integrals against $`Yq^{-m}q'`$, $`m\ge1`$, are zero.

**Lemma 3 (another contour).** Let $`q_0,q_1`$ be contours. Let $`E\ne0`$ with one fixed real number $`\arg E`$ for both, and $`0<2\theta^k_\infty+\arg E<\pi`$ for $`k=0,1`$. If $`h_{q_0}-E`$ is invertible, so is $`h_{q_1}-E`$. Then:

1. For $`s,s'\in\mathcal G`$ the matrix elements are equal: $`\iint s'_{q_0}(h_{q_0}-E)^{-1}s_{q_0}\,q_0'=\iint s'_{q_1}(h_{q_1}-E)^{-1}s_{q_1}\,q_1'`$.
2. For the sources $`s_{q_0},s_{q_1}`$ with $`s\in\mathcal G`$, and for one source in $`L^2`$ supported where $`q_0=q_1`$, the two solutions agree almost everywhere where $`q_0=q_1`$.

With one complex number $`E`$ and two different arguments the lemma is false. The [two sheets](continuum.md#4-the-two-sheets) are about that difference.

*Proof.* **Step 1 (real distortions).** Let $`\theta`$ be the angle of a contour and $`q_z=\rho e^{iz\theta}`$, $`z\in\mathbb C`$, $`q_z'=e^{iz\theta}(1+iz\rho\theta')`$. Fix $`E_0`$ with $`\operatorname{Im}E_0>0`$. The form $`a_{q_z}^E`$ on $`X`$ is analytic in $`(z,E)`$ near $`(0,E_0)`$, and invertible there since $`h-E_0`$ is. For $`s,s'\in\mathcal G`$ let
```math
F(z,E)=\iint s'_{q_z}\,(h_{q_z}-E)^{-1}s_{q_z}\,q_z' .
```
It is analytic, because $`s_{q_z}=1_{\{\rho\ge R_0\}}Y\rho^{-m}e^{-imz\theta}`$ is entire in $`z`$ with values in $`L^2`$, and sources of the first kind do not depend on $`z`$. For $`z=-i\sigma`$ with $`\sigma`$ real and small, $`q_z=\phi(\rho)=\rho e^{\sigma\theta(\rho)}`$ is real. It is a smooth increasing map of $`[0,\infty)`$ onto itself, the identity on $`[0,R_0]`$, and it maps $`[R_0,\infty)`$ onto itself. Substitution gives
```math
a_\phi^E(w\circ\phi,v\circ\phi)=a^E(w,v),\qquad s_\phi=s\circ\phi .
```
So the solution for $`\phi`$ is $`u\circ\phi`$, where $`u`$ is the one for the real axis, and $`F(-i\sigma,E)=F(0,E)`$. By the identity theorem $`F(z,E)=F(0,E)`$ near $`(0,E_0)`$.

**Step 2 (one path for both contours).** Fix $`\alpha_0\in(0,\pi)`$ and put, for $`w`$ near $`[0,1]`$,
```math
E_w=|E|\,e^{i((1-w)\alpha_0+w\arg E)},\qquad q^k_w=\rho e^{iw\theta^k}\quad(k=0,1).
```
For real $`w\in[0,1]`$ the phase $`2w\theta^k_\infty+\arg E_w=(1-w)\alpha_0+w(2\theta^k_\infty+\arg E)`$ lies in $`(0,\pi)`$, so $`h_{q^k_w}-E_w`$ is coercive up to a compact term. This persists for $`w`$ in a complex neighborhood of $`[0,1]`$. Both families are analytic and invertible at $`w=0`$. So their inverses are meromorphic near $`[0,1]`$. Let $`F^k(w)`$ be the matrix element for $`s,s'`$. By Step 1 both equal $`F(0,E_w)`$ for small $`w`$. Hence $`F^0=F^1`$ as meromorphic functions near $`[0,1]`$.

**Step 3 (no pole).** By assumption $`F^0`$ is regular at $`w=1`$. Suppose the inverse for $`k=1`$ has a pole of order $`n\ge1`$ there, with leading coefficient $`A`$. Multiply $`F^1`$ by $`(w-1)^n`$ and let $`w\to1`$: $`\iint s'_{q_1}As_{q_1}q_1'=0`$ for all $`s,s'\in\mathcal G`$. By density $`A=0`$, a contradiction. So $`h_{q_1}-E`$ is invertible, and $`F^0(1)=F^1(1)`$ is the first claim.

**Step 4 (agreement).** Let $`s\in\mathcal G`$ and $`v_k=(h_{q_k}-E)^{-1}s_{q_k}`$. For all $`s'\in\mathcal G`$ we have $`\iint s'_{q_0}v_0q_0'=\iint s'_{q_1}v_1q_1'`$. Sources $`s'`$ of the first kind give $`v_0=v_1`$ for $`\rho<R_0`$. Those of the second kind and Lemma 2, with $`w_k=\int_{S^2}Yv_kq_k'd\omega`$, give $`v_0q_0'=v_1q_1'`$ almost everywhere on the common set, and $`q_0'=q_1'`$ almost everywhere there.

Let now $`g\in L^2`$ be supported in the common set and $`u_k=(h_{q_k}-E)^{-1}g`$. By symmetry of the forms
```math
\iint s'_{q_k}u_kq_k'=\iint g\,(h_{q_k}-E)^{-1}s'_{q_k}\,q_k' ,
```
and the right side is the same for $`k=0,1`$ by the first part. As before $`u_0=u_1`$ on the common set. $`\square`$

## 4. Rotating a plateau

**Lemma 4 (local solutions are analytic).** *There are $`c_1>0`$ and $`C_1`$ such that the following holds. Let $`\Delta u=Wu`$ in a real ball of radius $`s`$ in $`\mathbb R^3`$. Let $`W`$ be holomorphic in the complex ball with the same center and radius, with $`|W|\le s^{-2}`$. Then $`u`$ extends to a holomorphic function on the complex ball of radius $`c_1s`$, and there $`|u|\le C_1s^{-3/2}\|u\|_{L^2}`$.*

*Proof.* By scaling let $`s=1`$. Cauchy's formula gives $`|\partial^\alpha W|\le C^{|\alpha|+1}|\alpha|!`$ on the real ball of radius $`\frac34`$. As $`W`$ is smooth, so is $`u`$. Fix an order $`m`$. For $`0\le j\le m`$ let $`M_j`$ be the largest $`L^2`$ norm of a derivative of $`u`$ of the order $`j`$ on the ball of radius $`\frac34-\frac j{4m}`$. Test the equation for a derivative $`\partial^\alpha u`$ of the order $`j`$ with $`\zeta^2\partial^\alpha\bar u`$, where the cutoff $`\zeta`$ is one on the next ball and has a gradient of at most $`Cm`$. This gives
```math
 M_{j+1}\le C m M_j+C\sum_{i=0}^j \binom ji C^{i+1}i!\, M_{j-i}\qquad(j<m).
```
Since $`\binom ji i!\le m^i`$, induction yields $`M_j\le (Km)^jM_0`$ for a fixed large $`K`$. Use this through the order $`m+2`$. A function in $`H^2`$ of a ball in $`\mathbb R^3`$ is bounded on a smaller ball, so on the ball of radius $`\frac14`$ all derivatives of the order $`m`$ are at most $`C^{m+1}m!\,\|u\|_{L^2}`$. The Taylor series converges on a complex ball and represents $`u`$. $`\square`$

**Lemma 5 (rotating a plateau).** There are a number $`K_1>1`$ and a constant $`C=C(U)`$ such that the following holds for all $`\rho_0\ge K_1R_*`$, $`0\le\alpha,\alpha'\le\pi/2+\delta`$ and $`E\in\mathbb C`$. Let $`u`$ solve $`(h_q-E)u=0`$ for $`\rho\in(\rho_0/K_1,K_1\rho_0)`$, where $`\theta=\alpha`$ on this interval. Then $`u`$ extends to a function holomorphic in $`r`$ for $`\frac12\rho_0<|r|<2\rho_0`$ and $`\arg r`$ between $`\alpha`$ and $`\alpha'`$, which solves the same equation, and there
```math
|u(r\omega)|\le e^{C(1+\sqrt{\rho_0}+|k|\rho_0)}\,\|u\|_{L^2(\rho_0/K_1<\rho<K_1\rho_0)} .
```

*Proof.* On the ray put $`x=e^{i\alpha}y`$, $`y`$ real. The function $`u/r`$ satisfies $`\Delta_y(\cdot)=2e^{2i\alpha}(U(e^{i\alpha}y)-E)(\cdot)`$. The coefficient is holomorphic for complex $`y`$ with $`|y-y_0|\le c|y_0|`$, $`y_0`$ real, $`|y_0|\ge R_*`$, and bounded there by $`C(|y_0|^{-1}+|E|)`$. Apply Lemma 4 with $`s=c_2|y_0|M^{-1/2}`$, $`M=1+\rho_0+|E|\rho_0^2`$. It gives $`u`$ on the rays of angle $`\alpha\pm c_3M^{-1/2}`$, $`c_3=c_1c_2/2`$, on an annulus whose logarithmic width has shrunk by $`O(c_2M^{-1/2})`$. After $`O(\sqrt M/c_3)`$ steps every angle between $`\alpha`$ and $`\alpha'`$ is reached. The total loss of logarithmic width is at most a number that does not depend on $`c_2`$. It determines $`K_1`$. Then $`c_2`$ is chosen small, depending on $`K_1`$ and $`U`$, so that $`|W|\le s^{-2}`$. The norm $`\|u\|_{L^2(d\rho\,d\omega)}`$ on a ray is the norm of $`u/r`$ in $`L^2(dy)`$. In the supremum norm each step costs a fixed factor. The first step, from $`L^2`$ to the supremum, costs a power of $`M`$, which $`e^{C\sqrt M}`$ absorbs, as it does the factor $`|r|`$. $`\square`$

**Gluing.** Let $`v`$ be the solution of $`(h_q-E)v=s`$ for a contour $`q`$ with a plateau as in Lemma 5, without a source there. Let $`\hat q`$ differ from $`q`$ only for $`\frac12\rho_0<\rho<2\rho_0`$, with values in the region of Lemma 5. Then $`v`$, replaced there by $`u(\hat q(\rho)\omega)`$, solves the equation for $`\hat q`$. If $`h_{\hat q}-E`$ is invertible, it is *the* solution for $`\hat q`$.

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/ContinuumContourGeometry`, `ContinuumRadialCoulomb`, `ContinuumMolecularContour`, `ContinuumPhysicalForm`, `ContinuumExactWeakForm` |
| Lemma 1 | `Analysis/ContinuumContourCoercivity`, `ContinuumBasicEstimateBounded`, `ContinuumBasicEstimateUnbounded`, `ContinuumPhysicalH1` |
| The coercive estimate and the index | `Analysis/ContinuumFredholmPhysical`, `ContinuumFredholmInjective` |
| Lemma 2 | `Analysis/ContinuumMomentEquality`, `ContinuumMomentCircleBound`, `ContinuumMomentCumulative`, `ContinuumMomentPhysicalAE` |
| Density | `Analysis/ContinuumMatrixTestDensity`, `ContinuumWeightedMomentDensity` |
| Lemma 3, steps 1 and 2 | `Analysis/ContinuumRealDistortion`, `ContinuumRealWarpMatrix`, `ContinuumMatrixPathIdentity` |
| Lemma 3, steps 3 and 4 | `Analysis/ContinuumFredholmPole`, `ContinuumMatrixEndpoint`, `ContinuumMatrixInnerAgreement`, `ContinuumMatrixGeneratorAgreement` |
| Lemma 4 | `Analysis/UnitAnalyticInterior`, `UnitHolomorphicExtension` |
| Lemma 5 | `Analysis/ContinuumPlateauRotationBall`, `ContinuumPlateauStep` |
| Gluing | `Analysis/ContinuumLensCurve`, `ContinuumLensTransfer`, `ContinuumLensPlateauWeak` |

The other files `Analysis/Continuum…` hold steps of these. Lean uses the function $`u=v/r`$ in $`H^1(\mathbb R^3)`$ in place of the reduced function $`v`$. In Lemma 2 it bounds the kernel on the circle by a product of fractional powers. For the gluing it moves the moments of the solution from one curve to the other inside the region of Lemma 5, and then uses Lemma 2.
