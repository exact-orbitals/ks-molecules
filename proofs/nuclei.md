# A zero on all levels is impossible

If the zero of the last electron [passes to all its levels](all-levels.md), no nucleus is off the origin. This is the last step of the proof that the density is [positive](positivity.md). The notation is that of the [overview](README.md#notation). Words and symmetries are those of the page on [all levels](all-levels.md#statement).

## Statement

Let $`h=-\frac12\Delta-V`$ with $`V(y)=\sum_aZ_a/|y-R_a|`$.

> **Theorem.** Let some $`R_a\ne0`$, and let $`b<0`$ and an open set $`\mathcal O\subset\mathbb R^3`$ have the property in the theorem on [all levels](all-levels.md#statement): for every $`n\in\mathcal O`$ there are orthonormal $`e,f\perp n`$ and $`A\in W_b`$, $`A\ne0`$, such that for $`\zeta=e+if`$ and for $`\zeta=e-if`$ the following holds. For every symmetry $`S`$ with $`SA\ne0`$ there is $`u\in W_b`$ with $`Su\ne0`$ such that all words of $`Su`$ are zero at the origin. Then $`\mathcal O`$ is empty.

**The idea.** Integrals of a word against $`e^{-\kappa|y|}`$ times a polynomial measure its zero at the origin for $`\kappa\to\infty`$. The derivative $`\partial_\zeta u`$ of a word is not in any level. But the words are its projections to the levels, and by the page on the [continuum](continuum.md) this is enough. So two relations between the leading coefficients of these integrals pass from the levels to $`\partial_\zeta u`$. They show that a zero of all words has a higher and higher order, and then the words are zero. The only exception is that all nuclei lie on one line through the origin. There a complex reflection at the line is a symmetry that removes it.

**The choice of $`n`$.** Suppose that $`\mathcal O`$ is not empty. Almost every $`n`$ has the following properties, so we choose $`n\in\mathcal O`$ with them. For all $`R_a\ne0`$ and all $`R_b\ne0`$, $`b\ne a`$: $`n\cdot R_a\ne0`$, $`R_a`$ is not parallel to $`n`$, and $`R_a/|R_a|^2-R_b/|R_b|^2`$ is not parallel to $`n`$. Only the direction of $`n`$ matters, so let $`|n|=1`$. Fix $`\zeta=e+if`$ until section 4.

## 1. Moments

**Coordinates.** Let $`\xi=\zeta\cdot y`$, $`\eta=\bar\zeta\cdot y`$, $`t=n\cdot y`$. Then $`|y|^2=\xi\eta+t^2`$, $`\Delta=4\partial_\xi\partial_\eta+\partial_t^2`$ and $`\partial_\zeta=2\partial_\eta`$. Near the origin $`V=Z/|y|+V_0`$, where $`Z\ge0`$ is the charge at the origin and $`V_0`$ has a convergent expansion in monomials.

**Moments.** Let $`\chi`$ be a cutoff to a small ball that depends only on $`|y|`$, and
```math
I_{ijkq}(\kappa;u)=\int|y|^{q-1}e^{-\kappa|y|}\,\chi\,\xi^i\eta^jt^k\,u\,dy .
```
Then $`I_{ijkq}'=-I_{ijk,q+1}`$. If $`(h+c)u=F`$ near the origin, put $`\kappa_c=\sqrt{2c}`$. The equation, tested with $`e^{-\kappa|y|}\chi\,\xi^i\eta^jt^k`$, gives with $`m=i+j+k`$, up to terms that are exponentially small in $`\kappa`$,
```math
\tfrac12(\kappa^2-\kappa_c^2)\,I_{ijk0}'+\big((m+1)\kappa-Z\big)I_{ijk0}=I_{ijk1}(F+V_0u)+2ij\,I_{i-1,j-1,k,1}+\tfrac12k(k-1)\,I_{i,j,k-2,1}. \tag{1}
```
The homogeneous solution of (1) decays like $`\kappa^{-2(m+1)}`$.

**Orders.** An order is a pair $`N=(N_0,N_1)`$ of an even and an odd number with $`|N_0-N_1|=1`$, for even and for odd powers of $`t`$. Write $`N_k`$ for the entry with the parity of $`k`$. We say that $`u`$ *vanishes below* $`N`$ if $`\kappa^{2(m+1)}I_{ijk0}\to0`$ whenever $`2j+k<N_k`$. The factor $`\xi`$ does not count: the order describes the zero of $`u`$ on the null line $`\xi=t=0`$, not the zero at the origin in $`|y|`$. The size that belongs to $`N`$ is
```math
I_{ijkq}\sim\kappa^{-(2+2i+k+q+N_k)}. \tag{2}
```
For $`q=0`$ this is smaller than the homogeneous solution exactly if $`2j+k<N_k`$.

**Lemma 1 (size).** *Let $`hu=bu`$ near the origin, $`u\in L^2`$, and let $`u`$ vanish below $`N`$. Then $`I_{ijkq}=O(\kappa^{-(2+2i+k+q+N_k)+1/4})`$.*

*Proof.* The inequality of Cauchy and Schwarz gives a bound that is too large by a fixed power of $`\kappa`$. Equation (1) wins a factor $`\kappa^{-2}`$ in each step, because a monomial of $`V_0`$ raises the exponent by at least the amount by which it changes the order. If $`2j+k<N_k`$, integrate (1) from infinity, otherwise from $`\kappa_c`$. $`\square`$

The same proof is uniform for families $`(h+c)v_c=F`$ with $`c\to\infty`$. The bounds then have a factor $`(\kappa/\kappa_c)^{\pm1/4}`$. The sign is a plus or a minus, so that the integration from infinity and from $`\kappa_c`$ both converge.

**Lemma 2 (expansion).** *An eigenfunction $`u`$ is $`\sum_kg_k`$ near the origin, with continuous $`g_k`$ that are homogeneous of the degree $`k`$. So $`I_{ijkq}`$ has an asymptotic expansion in powers of $`1/\kappa`$ with integer exponents. If all moments decay faster than every power, then $`u=0`$.*

*Proof.* The quadratic map $`\Phi:\mathbb R^4\to\mathbb R^3`$ of Kustaanheimo and Stiefel has $`|\Phi(a)|=|a|^2`$ and $`\Delta(u\circ\Phi)=4|a|^2(\Delta u)\circ\Phi`$. So $`\tilde u=u\circ\Phi`$ is bounded and solves
```math
\Delta\tilde u=-8\big(Z+|a|^2(V_0\circ\Phi+b)\big)\tilde u
```
off the point $`a=0`$, hence also across it. The coefficient is analytic, so $`\tilde u`$ is analytic. The part of degree $`2k`$ of its power series is $`g_k\circ\Phi`$. If all moments decay fast, then every $`g_k`$ is orthogonal to all polynomials on the sphere, and $`g_k=0`$. So $`u=0`$ near the origin, and everywhere, since $`u`$ is analytic off the nuclei. $`\square`$

**Leading coefficients.** By Lemmas 1 and 2 the limit
```math
L_{ijkq}(u)=\lim_{\kappa\to\infty}\kappa^{2+2i+k+q+N_k}I_{ijkq}(\kappa;u)
```
exists for every eigenfunction $`u`$ that vanishes below $`N`$: the exponents in the expansion are integers, so the loss of $`1/4`$ does not matter. The leading terms of $`I'=-I_{q+1}`$ and of (1) give
```math
L_{ijk,q+1}=(2+2i+k+q+N_k)L_{ijkq},\qquad \tfrac12(2j+k-N_k)L_{ijk0}=2ij\,L_{i-1,j-1,k,1}+\tfrac12k(k-1)L_{i,j,k-2,1}. \tag{3}
```
By induction $`L_{ijkq}=0`$ if $`2j+k<N_k`$. If $`L_{ijk0}=0`$ for all $`i,j,k`$ with $`2j+k=N_k`$ and $`k`$ of one parity, then $`u`$ vanishes below the order with this entry raised by $`2`$.

## 2. Two relations

Let all words of some eigenfunction vanish below $`N`$, and let $`u`$ be one of these words, in the level $`b'`$. Then
```math
(h-b')\,\partial_\zeta u=(\partial_\zeta V)\,u . \tag{4}
```
For large $`c`$ let $`v_c=(h+c)^{-1}\partial_\zeta u`$ and $`\phi_c=\partial_\zeta u-(b'+c)v_c`$. By (4), $`(h+c)\phi_c=(\partial_\zeta V)u`$: the right side does not depend on $`c`$. Since $`\zeta`$ is a null vector, $`(h+c)(\xi u)=(b'+c)\xi u-\partial_\zeta u`$. So $`v_c=(b'+c)(h+c)^{-1}(\xi u)-\xi u`$, and this decays exponentially.

**Lemma 3 (from the levels to $`v_c`$).** *$`v_c`$ vanishes below $`N`$ for all large $`c`$. Let*
```math
T(w)=\sum_xa_x\lim_{\kappa\to\infty}\kappa^{2(m_x+1)}I_x(\kappa;w)
```
*be a finite sum over $`x=(i,j,k)`$, $`q=0`$, with $`2j+k=N_k`$ and $`m_x=i+j+k`$, and let $`T`$ be zero on all words. Then $`T(v_c)`$ exists and is zero for all large $`c`$.*

*Proof.* The argument for $`T`$ also shows the first claim: use it for one monomial with $`2j+k<N_k`$ after the other, in the order of $`2j+k`$. So let $`v_c`$ vanish below $`N`$. By (1) with $`F=\partial_\zeta u`$ the derivative of $`\kappa^{2(m+1)}I_{ijk0}(\kappa;v_c)`$ is integrable at infinity, so the limits in $`T(v_c)`$ exist.

The projection of $`\partial_\zeta u`$ to a level is a word, so $`T`$ is zero on it. Take numbers $`c_i`$ and $`\alpha_i`$ with $`\sum_i\alpha_i(-c_i)^k=0`$ for $`0\le k<M`$, and put $`u_k=\sum_i\alpha_i(-c_i)^kv_{c_i}`$ for $`k\le M`$. Then $`hu_k=u_{k+1}`$ for $`k<M`$, since $`hv_c=\partial_\zeta u-c\,v_c`$. These equations and (1) show, as in Lemma 1, that $`|T(u_0)|\le C\sum_{k\le M}\|u_k\|`$ with norms in $`L^2`$ on a ball, if $`M`$ is large enough. The projections $`(P_{b''}u_0,\dots,P_{b''}u_M)`$ to a level $`b''`$ satisfy the same equations, and $`P_{b''}u_0`$ is a multiple of a word. By the theorem on the [continuum](continuum.md#statement) and the theorem of Hahn and Banach, $`(u_0,\dots,u_M)`$ is on this ball a limit in $`L^2`$ of sums of such projections. So $`T(u_0)=0`$.

This holds for all such $`\alpha`$, so the function $`c\mapsto T(v_c)`$ is a polynomial. By the uniform form of Lemma 1 it tends to zero as $`c\to\infty`$. So it is zero. $`\square`$

**Relation 1 (one more factor $`\xi`$).** *If $`\sum_xa_xL_x(u)=0`$ for all words $`u`$, with $`2j+k=N_k`$ and $`q=0`$ in all terms, then also, for all words,*
```math
\sum_{x=(i,j,k)}\frac{a_x}{2(i+j+k+1)}\,L_{i+1,j,k,0}(u)=0 .
```

*Proof.* Equation (1) for $`u`$ and the monomial $`\xi^{i+1}\eta^jt^k`$, minus (1) for $`\xi u`$ and $`\xi^i\eta^jt^k`$, is
```math
\kappa I_{i+1,j,k,0}(u)=I_{ijk1}(\partial_\zeta u)+2j\,I_{i,j-1,k,1}(u) .
```
The last term is of lower order, since $`2(j-1)+k<N_k`$. With $`I_{ijk0}'=-I_{ijk1}`$ this gives $`\lim\kappa^{2(m+1)}I_{ijk0}(\partial_\zeta u)=L_{i+1,j,k,0}(u)/(2(m+1))`$. So the sum is $`T(\partial_\zeta u)`$. By Lemma 3 it is $`T(\phi_c)`$ for all large $`c`$, and $`T(\phi_c)\to0`$ as $`c\to\infty`$ by the uniform form of Lemma 1. $`\square`$

Let $`\sum w_{abd}\,\xi^a\eta^bt^d`$ be the expansion of $`\partial_\zeta V_0`$.

**Relation 2 (balance).** *Let $`k\in\{0,1\}`$ and $`k<N_k`$. For all $`m`$ and all words $`u`$ we have*
```math
\sum_{b,d\ge0,\;N_{k+d}+d=N_k}w_{0bd}\,L_{m,b,k+d,1}(u)=0 .
```

*Proof.* The left side is the leading coefficient $`\mu`$ of $`I_{m0k1}\big((\partial_\zeta V_0)u\big)`$. The other part $`-Z\xi|y|^{-3}u`$ of $`(\partial_\zeta V)u`$ is smaller: $`I_{m,0,k,q+3}(\xi|y|^{-3}u)=I_{m+1,0,k,q}(u)`$, and for $`k<N_k`$ the two leading coefficients of $`I_{m+1,0,k,q}(u)`$ are zero by (1). Now $`g=I_{m0k0}(\phi_c)`$ solves (1) without the last two terms, since $`\xi^mt^k`$ is harmonic. With $`\gamma=m+k+1`$ and $`s=3+2m+k+N_k`$, which is larger than $`2\gamma`$,
```math
\tfrac12(\kappa^2-\kappa_c^2)g'+\gamma\kappa g=\mu\kappa^{-s}+E,\qquad |E|\le\delta\,\kappa^{-s}\,\kappa/\kappa_c,\qquad \kappa^{2\gamma}g\to0 .
```
Here $`E`$ consists of $`Zg`$, $`I_{m0k1}(V_0\phi_c)`$, the part with $`-Z\xi|y|^{-3}u`$ and the rest of $`I_{m0k1}((\partial_\zeta V_0)u)`$, and $`\delta\to0`$ as $`c\to\infty`$. If $`|\mu|>\delta s/(s-2\gamma)`$, then with a suitable $`w\ge0`$ the function $`(\kappa^2-\kappa_c^2)^\gamma\big(\mathrm{Re}(\bar\mu g)-w\kappa^{-s}\big)`$ is strictly increasing. But it is zero at $`\kappa_c`$ and tends to zero at infinity. So $`|\mu|\le\delta s/(s-2\gamma)`$ for every $`c`$, and $`\mu=0`$. $`\square`$

**The coefficients.** On $`\xi=0`$ one has $`|y-R|^2=|R|^2\big(1-\mu\eta-\tau t+t^2/|R|^2\big)`$ with $`\mu=\xi(R)/|R|^2`$ and $`\tau=2t(R)/|R|^2`$. With the coefficients $`c_b>0`$ of $`(1-x)^{-3/2}=\sum c_bx^b`$
```math
w_{0b0}=c_b\sum_{R_a\ne0}\frac{Z_a}{|R_a|}\mu_a^{b+1},\qquad w_{0b1}=(b+1)c_{b+1}\sum_{R_a\ne0}\frac{Z_a}{|R_a|}\mu_a^{b+1}\tau_a . \tag{5}
```

## 3. A higher order

Let $`N^{(k)}`$ be the order with the entry $`k`$ at the parity of $`k`$ and $`k+1`$ at the other: $`(0,1),(2,1),(2,3),(4,3),\dots`$ To pass from $`N^{(k)}`$ to $`N^{(k+1)}`$ we need $`L_{ijl0}=0`$ for $`2j+l=k`$. Since $`t^2=|y|^2-\xi\eta`$, it is enough to have this for $`l=\varepsilon`$, where $`\varepsilon\in\{0,1\}`$ has the parity of $`k`$, and $`j=\rho=(k-\varepsilon)/2`$. By (3), $`L_{m,\rho+s,\varepsilon,0}`$ is a positive multiple of $`L_{m-s,\rho,\varepsilon,0}`$, and it is zero for $`s>m`$.

**From $`N^{(0)}`$ to $`N^{(1)}`$.** Let every word be zero at the origin. Then $`L_{0000}=0`$ on all words. Relation 1 gives $`L_{m000}=0`$ for all $`m`$, by induction.

**From $`N^{(k)}`$ to $`N^{(k+1)}`$, $`k\ge2`$.** In Relation 2 with the exponent $`\varepsilon`$ of $`t`$ only $`d=0`$ occurs. So for all $`m`$
```math
\sum_{s\le m}(\text{positive number})\;w_{0,\rho+s,0}\;L_{m-s,\rho,\varepsilon,0}=0 .
```
If $`w_{0,\rho+s,0}\ne0`$ for some $`s`$, the first such $`s`$ gives $`L_{m,\rho,\varepsilon,0}=0`$ for all $`m`$ by induction. If all of these numbers were zero, then by (5) and the determinant of Vandermonde $`\sum Z_a/|R_a|=0`$ over the nuclei with the same $`\mu_a\ne0`$. This is impossible for positive charges, and $`\mu_a\ne0`$ since $`R_a`$ is not parallel to $`n`$.

So if all words vanish below $`N^{(2)}`$, then they vanish below every order, and they are zero by Lemma 2.

**At $`N^{(1)}=(2,1)`$.** Here Relation 2 with $`k=0`$ has the terms $`d=0`$ and $`d=1`$. Put
```math
\alpha=\sum_m\frac{L_{m100}}{4^mm!(m+1)!}x^m,\quad \beta=\sum_m\frac{L_{m010}}{4^mm!(m+1)!}x^m,\quad p=\sum_s(s+1)w_{0,s+1,0}\,x^s,\quad q=\sum_sw_{0s1}x^s .
```
Then Relation 2 is $`p\alpha+q\beta=0`$. Relation 1 turns $`\alpha,\beta`$ into multiples of their derivatives, so $`p\alpha'+q\beta'=0`$ too. Hence $`(pq'-p'q)\beta=0`$. If $`\beta=0`$ for all words, then all words vanish below $`N^{(2)}`$, and they are zero. Otherwise $`q=Cp`$ with a number $`C`$, since $`p\ne0`$ as above. That is
```math
\sum_{R_a\ne0}\frac{Z_a}{|R_a|}\,\mu_a^{b+1}(\tau_a-C\mu_a)=0\quad\text{for all }b\ge0 .
```
The $`\mu_a`$ are distinct and not zero, so $`2t(R_a)=C\,\xi(R_a)`$ for all $`R_a\ne0`$. Since $`t(R_a)\ne0`$, the vector $`R_b-\frac{t(R_b)}{t(R_a)}R_a`$ is annihilated by $`t`$ and $`\xi`$, so it is zero. This proves:

> **Proposition.** If $`u\ne0`$ is an eigenfunction and all its words are zero at the origin, then they vanish below $`(2,1)`$, some word $`G`$ has $`L_{m010}(G)\ne0`$ for some $`m`$, and all nuclei lie on one line through the origin.

The property in the theorem with the identity as the symmetry gives such a $`u`$. So all nuclei lie on one line through the origin.

## 4. All nuclei on one line

Let $`e_0`$ be a unit vector on the line, and $`e_1,e_2,e_0`$ orthonormal, with the coordinates $`\xi_0=(e_1+ie_2)\cdot y`$, $`\eta_0=\bar\xi_0`$, $`t_0=e_0\cdot y`$. Let $`T_\theta`$ be the reflection at a plane through the line with $`\xi_0\circ T_\theta=e^{i\theta}\eta_0`$ and $`t_0\circ T_\theta=t_0`$. It takes every level to itself.

**The complex reflection.** Each level has finite dimension, so for $`u`$ in a level $`u\circ T_\theta=\sum_me^{im\theta}w_m`$, a finite sum with $`w_m`$ in the level. For a number $`z\ne0`$ put $`\sigma u=\sum_mz^mw_m`$: this is the value of $`u\circ T_\theta`$ at $`e^{i\theta}=z`$. In detail, take a linear functional $`\Lambda`$ on the functions of $`\theta`$ with $`\Lambda(e^{im\theta})=z^m`$, and $`\sigma u(y)=\Lambda(\theta\mapsto u(T_\theta y))`$. Then $`\sigma`$ takes levels to levels, $`\sigma^2=1`$ on them, and $`\sigma u(0)=u(0)`$. Formally $`\sigma`$ takes $`\xi_0,\eta_0,t_0`$ to $`z\eta_0,z^{-1}\xi_0,t_0`$.

**The choice of $`z`$.** Write $`\xi=P\xi_0+Q\eta_0+\zeta_0t_0`$. Here $`4PQ+\zeta_0^2=0`$, because $`\zeta`$ is a null vector, and $`\zeta_0=\zeta\cdot e_0\ne0`$, because $`e_0`$ is not parallel to $`n`$. So $`z=Q/P`$ is possible, and $`\sigma`$ fixes $`\xi`$. From $`\zeta\cdot n=0`$ one finds that it takes $`t`$ to
```math
-t+\frac{2\,n\cdot e_0}{\zeta_0}\,\xi . \tag{6}
```

**$`S=\tfrac12(1+\sigma)`$ is a symmetry.** For real $`\theta`$, $`P_{b''}\big((\zeta\cdot T_\theta y)^k\,u\circ T_\theta\big)=\big(P_{b''}(\xi^ku)\big)\circ T_\theta`$. Both sides are trigonometric polynomials in $`\theta`$, and $`\Lambda`$ gives $`P_{b''}(\xi^k\sigma u)=\sigma P_{b''}(\xi^ku)`$. By (1) of the page on [all levels](all-levels.md#1-chains), $`\sigma`$ fixes all words of $`Su`$.

**A word $`G`$ with $`\sigma G=G`$ has $`L_{m010}(G)=0`$ at the order $`(2,1)`$.** Apply $`\Lambda`$ to the moment of $`G\circ T_\theta`$ with $`\xi^mt`$, and move $`T_\theta`$ to the monomial. By (6)
```math
2\,I_{m010}(\kappa;G)=\frac{2\,n\cdot e_0}{\zeta_0}\,I_{m+1,0,0,0}(\kappa;G) .
```
By (2) the right side is of the size $`\kappa^{-(2m+6)}`$, while the left side has the leading term $`2L_{m010}\,\kappa^{-(2m+4)}`$.

With the proposition this shows $`SA=0`$: otherwise there is $`u\in W_b`$ with $`Su\ne0`$ whose words all are zero at the origin, and some word of $`Su`$ has $`L_{m010}\ne0`$. So $`\sigma A=-A`$.

**Both null vectors.** The same holds for $`\bar\zeta`$, with $`z'=1/\bar z`$ and a map $`\sigma'`$. Suppose $`|z|=1`$, that is $`|P|=|Q|`$. Write $`t=\tau\xi_0+\bar\tau\eta_0+(n\cdot e_0)t_0`$ and $`X=\tau Q+\bar\tau P`$. From $`\zeta\cdot n=0`$ we have $`X=-\tfrac12(n\cdot e_0)\zeta_0`$, and $`|P|=|Q|`$ gives $`X^2\,\bar P\bar Q=|P|^2|X|^2\ge0`$. But $`X^2\bar P\bar Q=-\tfrac1{16}(n\cdot e_0)^2|\zeta_0|^4<0`$. So $`|z|\ne1`$, and $`z^m\ne z'^m`$ for $`m\ne0`$.

**The end.** $`\sigma A=-A=\sigma'A`$ gives $`\sum_m(z^m-z'^m)w_m=0`$ with $`A\circ T_\theta=\sum_me^{im\theta}w_m`$. Evaluate this at $`T_\theta y`$, where $`w_m(T_\theta y)=e^{-im\theta}w_m(T_0y)`$: since the $`e^{im\theta}`$ are independent, $`w_m=0`$ for $`m\ne0`$. So $`A\circ T_\theta=w_0`$ for all $`\theta`$. Every $`y`$ is fixed by some $`T_\theta`$, so $`A=w_0`$ and $`\sigma A=A`$. Hence $`A=0`$, a contradiction. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1, coordinates and (1) | `Analysis/FrameMonomials`, `LaplaceIntegrals`, `NearNucleus`, `Moments` |
| §1, Lemma 1 | `Analysis/MomentEquation`, `MomentBounds`, `MomentSize`, `ThresholdLimits`, `ShiftedFamily` |
| §1, Lemma 2 | `Analysis/NucleusLift`, `PointSingularity`, `AnalyticEigenfunctions`, `HomogeneousExpansion`, `HomogeneousMoments`, `SphereMoments` |
| §1, (3) | `Analysis/LeadingMoments` |
| §2, (4), $`v_c`$ and $`\phi_c`$ | `Analysis/DerivativeEquation`, `DerivativeMoments`, `DerivativeResolvent` |
| §2, Lemma 3 | `Analysis/NearLinear`, `NearChains`, `SpreadFromLevels` |
| §2, the relations | `Analysis/LeadingBalance`, `LeadingDerivative`, `LeadingRelations`, `WordRelations` |
| §2, (5) | `Analysis/PotentialExpansion`, `NucleusPotential` |
| §3 | `Analysis/WordWeights`, `RaisedOrder`, `SourceRatio`, `NucleiOnLine` |
| §4 | `Analysis/CircleModes`, `AxisReflections`, `AxisSymmetry`, `SymmetricWords`, `AxisRatio`, `Proofs/NoZeroOnAllLevels` |

The statement is `NoZeroOnAllLevels` in `Statements/OneElectron.lean`.
