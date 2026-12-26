# When two electrons stay

Let the electrons at $`X`$ leave, and let two electrons at $`x`$ and $`y`$ stay. The coefficients of the [expansion](expansion.md) in $`X`$ are functions of $`x`$ and $`y`$, and they have an expansion of their own when $`x`$ leaves too. This page makes a [single solution](formal-solutions.md#the-definition) from the two expansions. The notation is that of the [overview](README.md#notation) and of the page on [formal solutions](formal-solutions.md).

**The idea.** The two expansions together are a series in $`X`$ and $`x`$ that solves the equation of all electrons order by order. In the ratio $`t=|x|/|X|`$ this is a differential equation of first order. It is singular at $`t=0`$, where the series begins, and at $`t=t_*`$, the ratio of the two rates. Near $`t_*`$ the solution is a polynomial in $`\log u`$ with $`u=1-t/t_*`$, up to a power of $`u`$. It stays a solution if $`\log u`$ is replaced by $`\log u+\lambda`$ everywhere, because $`\log u`$ enters the equation only through its derivatives. Back at $`t=0`$ this gives the free number $`\lambda`$ of a formal solution.

## Statement

> **Proposition.** Let $`\Psi`$ be a localized eigenvector of $`n\ge3`$ electrons that vanishes at the origin, with [escape data](escape.md#statement) for which two electrons stay. Then there is a single solution at some level $`b<0`$.

In this page $`m=n-2\ge1`$ electrons leave at $`X=(X_1,\dots,X_m)`$ with the rate $`D`$ in the directions of the cone $`\mathcal C`$. Put $`\varrho=|X|`$ and $`r=|x|`$. $`E`$ is the energy of $`\Psi`$ and $`L=E+\frac12D^2`$. By the [ion lemma](ion-at-infinity.md#statement) $`L`$ is the energy of a localized eigenvector of two electrons, so $`L<0`$.

## 1. The rate of the second electron

**The first expansion.** Let $`\Psi_{\sigma ss'}`$ be the components of $`\Psi`$, where $`s,s'`$ are the spins of the electrons at $`x`$ and $`y`$. Each function $`\Psi_{\sigma ss'}\pm\Psi_{\sigma s's}`$ is even or odd under the exchange of $`x`$ and $`y`$. The theorem on the [expansion](expansion.md#statement) gives coefficients $`F_j(l,X)`$, $`j\ge0`$, for each of these functions, with the grade zero. The values of $`F_j`$ are functions of $`(x,y)`$. They are even or odd, and they are zero for $`x=0`$ and for $`y=0`$. Let $`N_j`$ be the span of all values of the $`j`$-th coefficients of all these functions. It has finite dimension, and its functions have an exponential weight.

The formal equation of the order $`j`$, at suitable points $`(l,X)`$, says for each $`w\in N_j`$
```math
 (H_2-L)\,w=\sum_{h=1}^j\ \sum_{w'}p_{h,w'}\,w' ,                                                                             \tag{1}
```
where $`w'`$ runs over a basis of $`N_{j-h}`$, and $`p_{h,w'}`$ is a polynomial in $`(x,y)`$ of degree at most $`h-1`$. In particular $`(H_2-L)w=0`$ for $`w\in N_0`$. The space $`N_0`$ is not zero, by the argument on the page on [formal solutions](formal-solutions.md#one-electron-stays): otherwise all $`F_j`$ are zero, and $`\Psi`$ decays faster than its escape data allow.

**Rates.** Let $`d_J`$ be the supremum of all $`\sigma`$ such that $`e^{\sigma|x|}w\in L^2`$ for all $`w`$ in $`N_0,\dots,N_J`$. It is positive, and it does not increase with $`J`$.

*$`L+\frac12d_0^2`$ is a level.* Let $`w\ne0`$ be an even or odd function in $`N_0`$. With a factor that depends on the two spins it is antisymmetric, so it is a localized eigenvector of $`H_2`$ with the energy $`L`$. It has [escape data](escape.md#statement). Its two electrons [do not leave together](complete-escape.md), so one stays. The rate $`D'`$ of the escape data is the supremum of all $`\sigma`$ with $`e^{\sigma|x|}w\in L^2`$, and by the ion lemma $`L+\frac12D'^2`$ is a level. The number $`d_0`$ is the least of these rates for a basis of $`N_0`$.

**Lemma 1 (a weight for the other electron).** *Let $`w`$ be even or odd under the exchange of $`x`$ and $`y`$, with $`(H_2-L)w=g`$. Let $`d,\beta_0>0`$ and $`L+\frac12d^2<0`$, and let $`e^{(d-\varepsilon)|x|}w`$ and $`e^{(d-\varepsilon)|x|+\beta_0|y|}g`$ be in $`L^2`$ for every $`\varepsilon>0`$. Then there is $`\beta>0`$ with $`e^{(d-\varepsilon)|x|+\beta|y|}w\in L^2`$ for every $`\varepsilon>0`$.*

*Proof.* Let $`\varepsilon\le\frac d2`$. Take a small $`\delta>0`$ and a large $`R`$. For $`|x|\le\delta|y|`$ exchange the electrons: $`e^{(d-\varepsilon)|y|}w`$ is in $`L^2`$ there, and this is enough for small $`\delta`$ and $`\beta`$. For $`|y|\le2R`$ nothing is to be shown. For the rest let $`F=(d-\varepsilon)|x|+\beta\min(|y|,M)`$, and let $`\chi`$ be a cutoff with bounded derivatives that is one where $`|x|\ge\delta|y|`$ and $`|y|\ge2R`$, and zero where $`|x|\le\frac\delta2|y|`$ or $`|y|\le R`$. Test the equation with $`\chi^2e^{2F}\bar w`$. On the support of $`\chi`$ the attraction of the nuclei is at most $`C_\delta/R`$, and the repulsion is positive. So the quadratic form of $`\chi e^Fw`$ is at least $`c\,\|\chi e^Fw\|^2`$ with
```math
 c=-L-\tfrac12\big(d^2+\beta^2\big)-\frac{C_\delta}R>0
```
for small $`\beta`$ and large $`R`$. The derivatives of $`\chi`$ live in the two regions that are already treated. Let $`M\to\infty`$. $`\square`$

**The second expansion.** Fix $`J`$ and put $`d=d_J`$ and $`b=L+\frac12d^2`$. As $`d\le d_0`$, we have $`b<0`$. By (1) and Lemma 1, with an induction on $`j\le J`$, all even or odd functions in $`N_j`$ have the weights $`e^{(d-\varepsilon)|x|+\beta|y|}`$ with some $`\beta>0`$: the polynomials in (1) cost only a small part of the weight. So bases of $`N_0,\dots,N_J`$ form a system for the theorem on the [expansion](expansion.md#statement), where now one electron leaves at $`x`$ in the directions of the cone $`\mathbb R^3\setminus\{0\}`$, with the rate $`d`$, one electron stays at $`y`$, and $`b`$ stands in place of $`L`$. A function in $`N_j`$ has the grade $`j`$. In (1) the degree in $`x`$ is at most $`h-1`$, so it is less than the difference $`h`$ of the grades. The exponent of the theorem is the number
```math
 \gamma_d=1-\frac{Z-1}d .
```
So to each $`w\in N_j`$ belongs a series
```math
 e^{-dr}r^{-\gamma_d}\sum_{s\ge0}r^{\,j-s}\,C_{j,s}[w](\log r,x) ,                                                              \tag{2}
```
where $`C_{j,s}[w](l,x)`$ is a polynomial in $`l`$ with coefficients that are smooth and homogeneous of degree zero in $`x`$. Its values are functions of $`y`$ that are zero for $`y=0`$. By the part *Relations* of the theorem $`C_{j,s}[w]`$ is linear in $`w`$.

**Lemma 2.** *The number $`b`$ is a level. There is $`j_0\le J`$ such that*

1. *$`C_{j,s}=0`$ if $`j<j_0`$ or $`s<j_0`$,*
2. *$`C_{j_0,j_0}[w](l,x)`$ does not depend on $`l`$, has values in $`W_b`$, and is not zero for some $`w\in N_{j_0}`$.*

*Proof.* If all $`C_{j,s}`$ are zero, then by the part *Faster decay* of the theorem all functions in $`N_0,\dots,N_J`$ have a weight $`e^{(d+c)|x|}`$ with $`c>0`$, against the choice of $`d=d_J`$. Let $`j`$ be the least index for which some $`C_{j,s}`$ is not zero, and then let $`s`$ be the least one. The sources in (1) have lower indices $`j`$. So the formal equations of the orders $`s`$ and $`s+1`$ say
```math
 (h-b)\,C_{j,s}=0,\qquad P\,d\,(\partial_l+j-s)\,C_{j,s}=0 .
```
So $`C_{j,s}`$ has values in $`W_b`$. A polynomial in $`l`$ with the second property is zero if $`j\ne s`$, and it does not depend on $`l`$ if $`j=s`$. Hence $`s=j`$. Put $`j_0=j`$. This is part 2, and part 1 for $`j\le j_0`$. For $`j>j_0`$ induct on $`j`$ and then on $`s<j_0`$. A term of (1) with a function $`w'\in N_{j-h}`$ and a power $`r^k`$, $`k\le h-1`$, brings $`C_{j-h,s'}[w']`$ with $`s'=s+k-h\le s-1`$ into the equation of the order $`s`$. So the coefficients that enter in the orders $`s`$ and $`s+1`$ are zero, and the two equations hold again. As $`j>j_0>s`$, $`C_{j,s}=0`$. $`\square`$

The numbers $`L+\frac12d_J^2`$ are levels, and they are at most $`L+\frac12d_0^2<0`$. There are only [finitely many](one-electron.md#statement) such levels above $`L`$, and $`d_J`$ does not increase. So $`d_J`$ is one number $`d>0`$ for all large $`J`$. From now on $`d`$ and $`b=L+\frac12d^2`$ are these numbers. By the part *Averages* of the theorem a function determines its series. So the series (2) are the same for all large $`J`$, and they exist for all $`j`$.

## 2. The double series

By Lemma 2 one of the functions $`\Psi_{\sigma ss'}\pm\Psi_{\sigma s's}`$ has a coefficient $`F_{j_0}`$ with $`C_{j_0,j_0}[F_{j_0}(l,X)]\ne0`$ for some $`(l,X)`$. Take the coefficients $`F_j`$ of this function and insert the series (2) for $`w=F_j(\log\varrho,X)`$ in the first expansion. The terms of the same total degree in $`(X,x)`$ are $`e^{-D\varrho-dr}\,\Phi_i`$ with
```math
 \Phi_i=\varrho^{-\gamma-j_0}\,r^{-\gamma_d-i}B_i,\qquad
 B_i=\sum_{n\ge0}t^n\,C_{j_0+n,\,j_0+i}[F_{j_0+n}(\log\varrho,X)](\log r,x),\qquad t=\frac r\varrho .                           \tag{3}
```
Here $`\gamma=\gamma(X)`$ is the exponent of the first expansion. By Lemma 2 there are no terms with $`n<0`$ or $`i<0`$. For now $`B_i`$ is a formal series in $`t`$ whose coefficients are polynomials in $`\log\varrho`$ and $`\log r`$.

**The equation.** Let $`\mathcal M_p(X,x,y)`$ be the part of degree $`-p-1`$ in $`(X,x)`$ of the Coulomb energy of the $`m+1`$ tags $`X_1,\dots,X_m,x`$ in the presence of the electron at $`y`$. Put
```math
 \mathcal A_1=D\Big(\partial_\varrho+\frac{3m-1}{2\varrho}\Big)+d\Big(\partial_r+\frac1r\Big)+\mathcal M_0,\qquad
 \mathcal A_2=-\tfrac12(\Delta_X+\Delta_x)+\mathcal M_1,\qquad \mathcal A_p=\mathcal M_{p-1}\quad(p\ge3).
```
Then
```math
 (h-b)\,\Phi_i+\sum_{p=1}^i\mathcal A_p\Phi_{i-p}=0\qquad(i\ge0),                                                              \tag{4}
```
where $`|X_\nu-x|^{-1}`$ stands for its Taylor series in $`x`$. To see this, take the formal equation of the first expansion for fixed $`(l,X)`$ and write its terms with $`H_2-L`$ by (1). It is a linear relation between functions in the spaces $`N_j`$, with polynomials in $`(x,y)`$ as factors. By the part *Relations* it holds for the series (2). These series also solve (1) order by order. As $`H_2-L=(h-b)-\frac12\Delta_x+\frac12d^2-V(x)+|x-y|^{-1}`$, this is (4).

All $`\Phi_i`$ are zero for $`y=0`$. The values of $`\Phi_i`$ lie in one finite-dimensional space of functions of $`y`$ with an exponential weight. Indeed $`P\Phi_i`$ has values in $`W_b`$, and by (4)
```math
 Q\Phi_i=-S\,Q\sum_{p=1}^i\mathcal A_p\Phi_{i-p}                                                                              \tag{5}
```
with the [reduced inverse](one-electron.md#statement) $`S`$ of $`h-b`$. The operators $`\mathcal A_p`$ act on $`y`$ only as multiplications with finitely many polynomials.

## 3. The equation in the ratio

From now on $`X\in\mathcal C`$, and $`x\ne0`$ is not parallel to any $`X_\nu`$. Let $`\omega_\nu=X_\nu/\varrho`$ and $`\theta=x/r`$. By *the directions* we mean $`(X/\varrho,\theta)`$. Put
```math
 t_*=\frac dD,\qquad u=1-\frac t{t_*},\qquad \tau=\log\varrho+\log u=\log\Big(\varrho-\frac r{t_*}\Big),\qquad 0<t<t_*.
```
Then $`(D\partial_\varrho+d\,\partial_r)\,\tau=0`$ and $`(D\partial_\varrho+d\,\partial_r)\,t=d\,ut/r`$.

The operator $`\mathcal A_1`$ does not act on $`y`$. So the part of (4) in $`W_b`$, for $`i+1`$ in place of $`i`$, is
```math
 \mathcal A_1P\Phi_i=-\sum_{p=2}^{i+1}P\mathcal A_p\Phi_{i+1-p} .
```
Write $`PB_i=f`$ as a function of $`t`$, $`\tau`$ and the directions. The exponents $`\gamma`$ and $`\gamma_d`$ cancel the parts of $`\mathcal M_0`$ that depend only on $`X`$ or only on $`x`$. What is left is
```math
 d\,ut\,\partial_tf+\big(t^2U(t)-Dj_0t-d\,i\big)f=G_i,\qquad
 U(t)=\frac1t\sum_\nu\Big(\frac1{|\omega_\nu-t\theta|}-\frac1{|\omega_\nu|}\Big),                                                \tag{6}
```
where $`G_i`$ is made from $`\Phi_0,\dots,\Phi_{i-1}`$. The function $`U`$ is analytic for all $`t\ge0`$, also at $`t=0`$. For $`G_i=0`$ a solution is
```math
 H_i=t^i\,u^{-i-j_0}\,q(t),\qquad q(t)=\exp\Big(-\int_0^t\frac{s\,U(s)}{d\,(1-s/t_*)}\,ds\Big) .
```
Near $`t_*`$ the function $`q`$ is $`u^{\kappa_*}`$ times an analytic function without a zero, where
```math
 \kappa_*=\frac{t_*U(t_*)}D=\sum_\nu\frac1{|D\omega_\nu-d\,\theta|}-\sum_\nu\frac1{D|\omega_\nu|} .
```
With $`f=H_ig`$ the equation (6) becomes
```math
 \partial_tg=\frac{G_i}{d\,ut\,H_i}\qquad\text{for fixed }\tau .                                                               \tag{7}
```

**Admissible functions.** In what follows *analytic* functions of $`t`$ also depend smoothly on the directions, and near given directions they are holomorphic in one complex neighborhood of the point $`t`$ in question. A function of $`t\in(0,t_*)`$, $`\tau`$ and the directions is *admissible* if it is a polynomial in $`\tau`$ whose coefficients are analytic in $`t`$, have values in a finite-dimensional space of functions of $`y`$ with an exponential weight, and are

- near $`t=0`$ a finite sum of terms $`(\log t)^k\,a(t)`$ with $`a`$ analytic at $`t=0`$,
- near $`t=t_*`$ a finite sum of terms $`u^{\kappa_*-N}(\log u)^k\,a(t)`$ with $`a`$ analytic at $`t_*`$ and $`k,N\in\mathbb N`$.

Derivatives in $`t`$, $`\tau`$ and the directions, multiplied by $`t`$ in the first case, are admissible again: a derivative of $`u^{\kappa_*}`$ in the directions gives a factor $`\log u`$. The same is true for products with $`\log u`$, with $`1/u`$ and with functions that are analytic on $`[0,t_*]`$. If $`B_0,\dots,B_{i-1}`$ are admissible, so is $`G_i`$: a derivative in $`x`$ costs a factor $`1/r`$, a derivative in $`X`$ costs $`1/\varrho=t/r`$, the derivatives of $`\varrho^{-\gamma}`$ in the directions give $`\log\varrho=\tau-\log u`$, and $`\mathcal M_p`$ is $`r^{-p-1}`$ times a function that is analytic on $`[0,t_*]`$ and a polynomial in $`y`$.

**Lemma 3.** *Let $`G_i`$ be admissible.*

1. *A solution $`f`$ of (6) near one point of $`(0,t_*)`$ that is a polynomial in $`\tau`$ with analytic coefficients extends to an admissible solution on $`(0,t_*)`$.*
2. *Let the series $`\sum_{n\ge0}t^nf_n`$, with polynomials $`f_n`$ in $`\tau`$ and $`\log t`$, solve (6) formally at $`t=0`$. Then it is the expansion of an admissible solution.*

*Proof.* Use (7). Near $`t=0`$ its right side is a convergent sum of terms $`t^{n-i-1}(\log t)^k\tau^{k'}`$ with $`n\ge0`$ and bounded $`k,k'`$. Its primitives are convergent sums of terms $`t^{n-i}(\log t)^k\tau^{k'}`$ with $`n\ge0`$, and $`H_i`$ brings back the factor $`t^i`$. Near $`t_*`$ the factors $`u^{\kappa_*}`$ in $`G_i`$ and $`H_i`$ cancel. The primitives of $`u^{n}(\log u)^k`$, $`n\in\mathbb Z`$, are of the same kind. This proves part 1. For part 2 take the formal series $`g=f/H_i=\sum_nt^{n-i}g_n`$ and subtract a primitive of the right side of (7). The difference satisfies $`(n-i+\partial_{\log t})\,g_n=0`$ for all $`n`$. So only $`g_i`$ is left, and it is a polynomial in $`\tau`$ alone. Add it to the primitive. $`\square`$

**The double series converges.** *Each $`B_i`$ in (3) is the expansion at $`t=0`$ of an admissible function. These functions satisfy (4) for $`0<t<t_*`$, and they are zero for $`y=0`$.* Insert $`\log\varrho=\tau-\log u`$ and $`\log r=\log\varrho+\log t`$ in (3), and expand $`\log u`$ in powers of $`t`$. Now induct on $`i`$. $`QB_i`$ is given by (5), and $`S`$ is a linear map between finite-dimensional spaces. $`PB_i`$ solves (6) formally, so part 2 of Lemma 3 applies. Both sides of (4) are analytic in $`t`$ with the same expansion at $`t=0`$. The same argument gives the zero at $`y=0`$.

**The first term.** For $`i=0`$ we have $`QB_0=0`$ and $`G_0=0`$. So $`g`$ in (7) depends only on $`\tau`$, and
```math
 \Phi_0=\varrho^{-\gamma-j_0}\,r^{-\gamma_d}\,u^{-j_0}\,q(t)\,c(\tau),\qquad c(\tau)=C_{j_0,j_0}[F_{j_0}(\tau,X)](x) .                  \tag{8}
```
The polynomial $`c`$ is found from (3) for $`t\to0`$. Its values are in $`W_b`$, and it is not zero for some $`(X,x)`$.

## 4. A shift of the logarithm

Let $`\lambda`$ be a real number. Near $`t=t_*`$ let $`f^\lambda`$ be the function that comes from an admissible function $`f`$ if one replaces
```math
 \log u\ \text{ by }\ \log u+\lambda,\qquad u^{\kappa_*}\ \text{ by }\ e^{\lambda\kappa_*}u^{\kappa_*},\qquad \tau\ \text{ by }\ \tau+\lambda ,
```
and nothing else. So $`\log\varrho=\tau-\log u`$ and $`r`$ do not change. This is well defined, because a polynomial in $`\log u`$ whose coefficients are analytic at $`t_*`$ up to a power of $`u`$ is zero only if all coefficients are zero. The replacement respects sums, products with functions that are analytic at $`t_*`$ or have a pole there, operators in $`y`$, and all derivatives. For derivatives in the directions this is
```math
 (\partial\kappa_*)(\log u+\lambda)\,e^{\lambda\kappa_*}u^{\kappa_*}=\partial\big(e^{\lambda\kappa_*}u^{\kappa_*}\big) .
```
So the functions $`\Phi_i^\lambda`$ satisfy (4) near $`t_*`$, and they are zero for $`y=0`$.

**Back to small $`t`$.** *$`B_i^\lambda=e^{\lambda\kappa_*}\sum_k\lambda^kB_{i,k}`$ is a finite sum with functions $`B_{i,k}`$ that extend to admissible functions. With these extensions $`\Phi_i^\lambda`$ satisfies (4) for $`0<t<t_*`$ and is zero for $`y=0`$.* Near $`t_*`$ the form of $`B_i^\lambda`$ is clear. Induct on $`i`$. $`QB_i^\lambda`$ is given by (5). $`PB_i^\lambda`$ solves (6), where $`G_i^\lambda`$ is again $`e^{\lambda\kappa_*}`$ times a polynomial in $`\lambda`$ with admissible coefficients: a derivative of $`e^{\lambda\kappa_*}`$ in the directions gives a factor $`\lambda`$. The left side of (6) does not contain $`\lambda`$ or derivatives in the directions, so part 1 of Lemma 3 applies to each power of $`\lambda`$. The zero at $`y=0`$ extends because the functions are analytic in $`t`$. By (8)
```math
 \Phi_0^\lambda=e^{\lambda\kappa_*}\,\varrho^{-\gamma-j_0}\,r^{-\gamma_d}\,u^{-j_0}\,q(t)\,c(\tau+\lambda) .                             \tag{9}
```

## 5. The single solution

**The part without the outer tags.** Near $`t=0`$ insert $`\tau=\log\varrho+\log u`$ and $`\log t=\log r-\log\varrho`$:
```math
 \Phi_i^\lambda=e^{\lambda\kappa_*}\,\varrho^{-\gamma-j_0}\,r^{-\gamma_d-i}\sum_{n\ge0}\Big(\frac r\varrho\Big)^n\,b_{i,n}(\log\varrho,\log r,\lambda)
```
with polynomials $`b_{i,n}`$ whose coefficients are smooth functions of the directions. Take the terms with $`n=0`$. They have the least power of $`1/\varrho`$. In (4) every derivative in $`X`$ and every part of $`\mathcal M_p`$ that contains $`X`$ gives at least one more factor $`1/\varrho`$. So for fixed $`X`$ and with $`l_1=\log\varrho`$ the functions
```math
 \varphi_i(x)=e^{\lambda\kappa_*}\,r^{-\gamma_d-i}\,b_{i,0}(l_1,\log r,\lambda)
```
satisfy $`(h-b)\varphi_i+\sum_pA_p\varphi_{i-p}=0`$, where $`A_p`$ are the operators of a [formal solution](formal-solutions.md#the-definition) of the one tag $`x`$ with the rate $`d`$. This is an identity between polynomials in $`l_1`$. So it holds for every real number $`l_1`$, whatever $`\varrho`$ is. By (9) $`b_{0,0}=c(l_1+\lambda)`$.

**The choice of the constant.** There is a number $`l_0`$ such that $`c(l_0)\ne0`$ on a nonempty open set $`\mathcal W`$ of pairs $`(X,x)`$, which is invariant under multiplication of $`X`$ and of $`x`$ by positive numbers. Put $`l_1=l_0-\lambda`$, that is
```math
 B_i^{\rm single}(l,\lambda,x)=b_{i,0}(l_0-\lambda,\,l,\,\lambda) .
```
For fixed $`X`$ this is a formal solution of the tag $`x`$ with the rate $`d`$, the level $`b`$ and the phase $`\kappa_*`$:

1. It is a polynomial in $`l`$ and $`\lambda`$ with coefficients of the kind that is asked for.
2. $`B_0^{\rm single}=c(l_0)`$ depends neither on $`l`$ nor on $`\lambda`$, and it is a nonzero element of $`W_b`$.
3. All $`B_i^{\rm single}`$ are zero at $`y=0`$.
4. The equation holds for all $`r>0`$. The operators $`A_p`$ have the exact degree $`-p`$, so it also holds after a change of the unit of length, and this is the formal equation for all $`l`$.

**The phase.** For fixed $`X`$ the phase $`\kappa_X`$ in the definition of a single solution differs from $`\kappa_*`$ by the number $`\sum_\nu1/(D|\omega_\nu|)`$. Multiply the solution by $`e^\lambda`$ to the power of this number. Then the phase is $`\kappa_X`$. It is finite, because $`x`$ is not parallel to any $`X_\nu`$. For a change of $`\theta`$ in a direction perpendicular to $`\theta`$ its derivative is given by the vector
```math
 \sum_\nu\frac{D\,d\ \omega_\nu^\perp}{|D\omega_\nu-d\,\theta|^3} ,
```
where $`\omega_\nu^\perp`$ is the part of $`\omega_\nu`$ perpendicular to $`\theta`$. Turn $`X_1`$ alone about the axis $`\theta`$. This changes the first term, because $`\omega_1^\perp\ne0`$, and no other term. So the vector is not zero on an open set in $`\mathcal W`$, and with $`\mathcal W`$ made smaller $`\nabla_x\kappa_X\ne0`$ everywhere. This is a single solution at the level $`b`$. $`\square`$

The phase $`\kappa_X`$ comes from the repulsion between the tag $`x`$ and the outer tags, each with its own velocity. The case $`d=D`$ is not special.

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1, the spaces $`N_j`$ and the equation (1) | `Analysis/PairConeInitial`, `PairConeRebase`, `PairBasisRates` |
| §1, $`L+\frac12d_0^2`$ is a level | `Analysis/PairLevelAtRate` |
| Lemma 1 | `Analysis/PairExteriorWeight`, `PairSecondWeight` |
| §1, the least rate and the second expansion | `Analysis/PairRecordMinimum`, `PairStrictRecord`, `PairFullSystem`, `PairSecondExpansion` |
| Lemma 2 and the series (3) | `Analysis/PairDoubleCoefficients`, `PairSecondRemoval` |
| The equations (4) and (5) | `Analysis/PairSolution`, `PairBidegreeEquation`, `PairProjectedDecomposition` |
| The equations (6) and (7) | `Analysis/PairPhysicalCharacteristicODE`, `PairPhysicalIntegratingFactor`, `PairPhysicalPrimitiveEquation` |
| Admissible functions | `Analysis/PairAdmissibleAlgebra`, `PairCompactDirections`, `PairAdmissibleSource` |
| Lemma 3 | `Analysis/PairSmoothAnalyticGlobal`, `PairAdmissiblePrimitiveMatch` |
| The double series converges, and (8) | `Analysis/PairGrowthRecurrence`, `PairAllProjectedContinuation`, `PairLeadingConst` |
| §4 | `Analysis/PairRightShiftGerm`, `PairRightShiftCalculus`, `PairGlobalShiftInduction`, `PairGlobalLambdaVector` |
| §5 | `Analysis/PairInnerSeries`, `PairPhaseCarrier`, `PairGlobalSolution` |

The statement is `SingleFromTwo` in `Statements/Expansion.lean`, and the proof is `singleFromTwo` in `Proofs/SingleFromTwo.lean`. It joins four steps. `exists_pairConeInitial` gives the first expansion. `exists_rebase` and `EvaluationBasis.exists_of_evaluations` give the spaces $`N_j`$ with the equation (1). `EvaluationBasis.exists_secondRemoval` gives the second expansion with $`d`$ and $`j_0`$. `SecondExpansion.hasSingleSolution` does the rest. The other files `Analysis/Pair…` hold steps of these.

Three points differ in form:

- Lean takes for $`d`$ the least rate of all orders $`j`$ at once, and for $`j_0`$ the first order with this rate.
- Lean bounds the number of logarithms and the radii of convergence at $`t=0`$ and $`t_*`$ on compact sets of directions, around directions where the first term is not zero.
- In §5 Lean takes limits. For $`t\to0`$ each admissible function is close to one polynomial in $`\log t`$, and so are its derivatives. The other terms of $`\mathcal M_p`$ contain a power of $`t`$ and vanish in the limit.
