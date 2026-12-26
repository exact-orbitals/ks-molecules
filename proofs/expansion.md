# The expansion on a cone

Let some electrons leave in a cone of directions, and let $`r`$ be their distance. To a localized eigenvector belongs a formal series there: $`e^{-Dr}r^{-\gamma}`$ times powers of $`1/r`$ with logarithms of $`r`$. It solves the equation order by order, and it is zero only if the eigenvector decays faster in this cone. This page constructs the series, if at most two electrons stay. The notation is that of the [overview](README.md#notation).

**The idea.** The recursion works with averages of the solution over the positions of the electrons that leave, against fixed test functions that are scaled with the distance. All derivatives fall on the test functions. So one step of the recursion costs two derivatives of a test function and gains one power of the distance, and no estimate for derivatives of the solution enters. Estimates for the solution are needed in three places only: a polynomial bound at the start, the smoothness of one free function, and the case in which [all coefficients vanish](zero-expansion.md).

## Statement

$`m\ge1`$ electrons leave at the positions $`X\in\mathbb R^d`$, $`d=3m`$, $`r=|X|`$, in the directions of an open cone $`\mathcal C`$ on which the positions $`x_i`$ are nonzero and distinct. The other $`q\le2`$ electrons stay at $`y`$. Let $`D>0`$, let $`L<0`$ if $`q\ge1`$ and $`L=0`$ if $`q=0`$, let $`T=H_q-L`$, and let $`W`$ be the space of the [localized solutions](staying-electrons.md#statement) of $`Tw=0`$, with projection $`P`$, $`Q=1-P`$. By Lemmas 1 and 2 of that page $`W`$ has finite dimension and one common weight. The Coulomb energy of the electrons that leave has an expansion for $`|y|<c\,r`$,
```math
 V(X,y)=\sum_{h\ge0}M_h(X,y),\qquad M_h(tX,y)=t^{-h-1}M_h(X,y),
```
where $`M_h`$ is a polynomial of degree $`h`$ in $`y`$ and smooth in $`X\in\mathcal C`$. $`M_0`$ does not depend on $`y`$. Put
```math
 \gamma=\tfrac{d-1}2+\tfrac rD M_0,\qquad N=e^{-Dr}r^{-\gamma}.
```

**The system.** There are functions $`u_i`$ in $`H^1`$, each with a grade $`g_i\in\mathbb N`$, and
```math
 (H_n-L+\tfrac12D^2)u_i=\sum_{i'}\sum_{k<g_i-g_{i'}}S_{ii'k}u_{i'} ,                                                          \tag{1}
```
a finite sum over $`i'`$ of lower grade. $`S_{ii'k}`$ is a finite sum of products $`f(X)g(y)`$ with $`f`$ smooth on $`\mathcal C`$ and homogeneous of degree $`k`$, and with $`g`$ continuous of polynomial growth. For every compact $`K\subset\mathcal C`$ there is $`b>0`$ with
```math
 e^{(D-\epsilon)r+b|y|}u_i\in L^2(X\in\mathbb R_+K)\qquad\text{for all }\epsilon>0 .                                             \tag{2}
```

> **Theorem.** There are functions $`F_{i,s}(l,X)`$, polynomials in $`l`$ with coefficients smooth on $`\mathcal C`$, homogeneous of degree zero in $`X`$, with values in finite-dimensional spaces of functions of $`y`$ in $`H^2`$ with exponential weights, such that the series $`N\sum_sr^{g_i-s}F_{i,s}(\log r,X)`$ solve (1) order by order, and:
>
> 1. *Zeros and symmetry.* If $`u_i`$ vanishes when an electron that stays is at a point $`p`$, or is even or odd under an exchange of the electrons that stay, so are the functions of $`y`$ in all $`F_{i,s}`$.
> 2. *First coefficient.* If all expansions of lower grade vanish, then $`F_{i,s}=0`$ for $`s<g_i`$, and $`F_{i,g_i}`$ is free of $`l`$ with values in $`W`$.
> 3. *Faster decay.* On an open cone $`\mathcal C'\subset\mathcal C`$ all expansions up to a grade vanish exactly if on compact sets of directions in $`\mathcal C'`$ all $`u_i`$ up to this grade have a weight $`e^{(D+c)r+c|y|}`$ with some $`c>0`$.
> 4. *Relations.* If $`\sum_jT_ju_{i_j}=0`$ on $`\mathcal C`$, a finite sum with factors $`T_j`$ of the kind of $`S_{ii'k}`$ and of any degrees, then the same relation holds between the series, order by order.
> 5. *Averages.* The series is asymptotic to $`u_i`$. For $`a\in C_c^\infty(\mathcal C)`$, $`J\ge0`$ and $`\kappa>0`$ there are $`w>0`$ and $`C`$ such that for $`R\ge1`$ the functions $`\int a(X)e^{DRr}(Rr)^\gamma u_i(RX,y)\,dX`$ and $`\sum_{s<J}\int a(X)(Rr)^{g_i-s}F_{i,s}(\log Rr,X)\,dX`$ of $`y`$ differ by at most $`CR^{g_i-J+\kappa}`$ in $`L^2`$ with the weight $`e^{w|y|}`$.

If no electron stays, there is no variable $`y`$. The functions of $`y`$ are numbers, $`T=0`$, and $`W`$ consists of all numbers.

**How it is used.** If no electron stays, the theorem gives the [leading term](complete-escape.md#1-all-directions) of an eigenvector that has escape data with all electrons. If one electron stays, the theorem is used for one function of grade zero without a source, the eigenvector. If two electrons stay, it is used for the eigenvector first. The coefficients of this expansion are functions of two electrons. They solve a system of the form (1) with their index as the grade, and the theorem is used for this system when one of the two electrons leaves. The weights in $`y`$ may depend on $`s`$, so this is done for finitely many indices at a time.

**The formal equation.** For $`l\in\mathbb R`$ put $`\Phi_{i,s}=e^{-l\gamma}r^{g_i-s-\gamma}F_{i,s}(l+\log r,X)`$. Let
```math
 A_1=D\Big(\partial_r+\frac{d-1}{2r}\Big)+M_0,\qquad A_2=-\tfrac12\Delta_X+M_1,\qquad A_p=M_{p-1}\quad(p\ge3).
```
The equation of order $`J`$ is, for all $`l`$ and all $`X\in\mathcal C`$,
```math
 T\Phi_{i,J}+\sum_{s<J}A_{J-s}\Phi_{i,s}=\sum_{i',k}S_{ii'k}\Phi_{i',\,g_{i'}+J+k-g_i} .                                        \tag{3}
```
The operators have the exact degree $`-p`$, so $`l`$ stands for a change of the unit of length.

## 1. Bounds for the solution

**Lemma 1 (derivatives along rotations).** *Let $`K\subset\mathcal C`$ be compact and $`L_{ab}=X_a\partial_b-X_b\partial_a`$. Every product $`\Omega u_i`$ of operators $`L_{ab}`$ is in $`H^2`$ with weights as in (2), over $`K`$ and for $`r\ge1`$, $`|y|\le ar`$.*

*Proof.* Induct on the length, for all $`K`$. Multiply $`\Omega u_i`$ by a smooth function $`\zeta`$ of the directions, of $`|y|/r`$ and of $`r`$ that is one over $`K`$. It is a function in $`H^2`$ on all of space, so it has second derivatives in $`L^2`$, and $`v=\zeta' L_{ab}\zeta\Omega u_i`$ is in $`H^1`$. Rotations commute with $`\Delta_X`$ and with $`T`$, and $`V`$ is smooth on the support for small $`a`$. So $`v`$ solves its equation with a source in $`L^2`$, and hence it is in $`H^2`$. A cutoff energy estimate gives the weights. $`\square`$

**Gradients with weights.** Let $`G`$ have a bounded gradient on an open set $`\Sigma`$, and let $`e^Gu`$ and $`e^G(H_n-L+\tfrac12D^2)u`$ be in $`L^2(\Sigma)`$. Then $`e^G\nabla u`$ is in $`L^2`$ on every set with a positive distance from the complement of $`\Sigma`$, with a bound by these two norms. To see this, test the equation with $`\zeta^2e^{2G}\bar u`$ and use that the Coulomb energy is form bounded by $`-\Delta`$ with an arbitrarily small constant. By (2) for $`u_i`$ and for the $`u_{i'}`$ in the sources, this applies over compact sets of directions to $`G=(D-\epsilon)r+b|y|`$ with every $`\epsilon>0`$ and with a smaller $`b`$. No expansion of $`V`$ enters, so the region $`|y|>ar`$ is included.

**Lemma 2 (polynomial bound).** *For $`K\subset\mathcal C`$ compact there are $`a,b>0`$ and numbers $`B_i`$ such that for all $`\Omega`$ and all $`R\ge1`$:*
```math
 \int_{X\in RK,\ |y|\le ar}e^{2Dr}|\Omega u_i|^2\le C_\Omega R^{2B_i},\qquad \int_{X\in RK}e^{2Dr+2b|y|}|u_i|^2\le CR^{2B_i} .
```
*The number $`B_i`$ does not depend on $`\Omega`$.*

*Proof.* Here $`RK`$ stands for a compact set of $`X`$ scaled by $`R`$. Use the [weighted identity](escape.md#the-weighted-identity) with $`v=\theta\,\Omega u_i`$, where $`\theta`$ cuts off the directions, $`|y|\le ar`$, small $`r`$ and very large $`r`$, and with
```math
 F=(D-\epsilon)r-\eta(X)-A\log r .
```
$`\eta\ge0`$ is smooth and homogeneous of degree one, small with its derivatives, zero over $`K`$ and at least $`\eta_0r`$ where the cutoff in the directions varies. As $`\eta''X=0`$, the Hessian of $`F`$ has the radial entry $`A/r^2`$, no mixed entry and a tangential block of at least $`D/4r`$. Thus $`F''\ge0`$ and $`F''[\nabla F,\nabla F]\ge AD^2/2r^2`$. The other terms of the identity, $`\Delta^2F`$ and $`\nabla F\cdot\nabla V`$, are at most $`C/r^2`$ with $`C`$ independent of $`A`$ for large $`r`$. For large $`A`$ the identity gives
```math
 \int r^{-2}e^{2F}|v|^2\le\int e^{2F}|(H_n-L+\tfrac12D^2)v|^2 .
```
On the right there are three kinds of terms.

- *Rotations of the interaction* leave $`Cr^{-1}|\Omega'u_i|`$ with a shorter product $`\Omega'`$. This is bounded by the same estimate for $`\Omega'`$ with the same $`A`$.
- *Sources* have shorter products or lower grade, and $`|y|\le ar`$ turns a polynomial in $`y`$ into a power of $`r`$. They are bounded by induction on the grade, over a slightly larger compact set. So $`A`$ grows with the grade and not with $`\Omega`$.
- *The cutoffs* leave $`\nabla\theta\cdot\nabla(\Omega u_i)`$ and $`\Delta\theta\,\Omega u_i`$. Where the cutoff in the directions varies, $`F\le(D-\eta_0)r`$. Where the cutoff in $`|y|/r`$ varies, $`b|y|`$ is at least a multiple of $`r`$. In both places (2), Lemma 1 and the bound for gradients give a finite integral that does not depend on $`\epsilon\ge0`$. Where the outer cutoff in $`r`$ varies, near $`r=\varrho`$, the integral tends to zero for $`\varrho\to\infty`$, as long as $`\epsilon>0`$ is fixed.

So first let $`\varrho\to\infty`$ and then $`\epsilon\to0`$, by monotone convergence. This gives $`\int r^{-2-2A}e^{2Dr}|\Omega u_i|^2<\infty`$ over the cone of $`K`$ for $`|y|\le ar`$, which contains the first bound.

For the second bound, apply the [estimate for the electrons that stay](two-estimates.md#setting) to $`v=\theta u_i`$, now without the outer cutoff, with the exponent $`(D-\epsilon)r-\eta-A'\log r`$ and $`A'>A`$ large. For $`\epsilon>0`$ and a small $`\lambda>0`$ the function $`e^{F+\lambda|y|}v`$ is in $`L^2`$ by (2). The first bound controls $`e^Fv`$. The source with the weight $`e^{\lambda|y|}`$ consists of the terms with derivatives of $`\theta`$, which are bounded as before, and of the sources of lower grade, which are bounded by the second bound for $`u_{i'}`$ over a larger compact set. All bounds are uniform in $`\epsilon`$. Let $`\epsilon\to0`$. For $`|y|>ar/2`$ the second bound follows from (2) alone, since half of the weight $`e^{b|y|}`$ there outweighs $`e^{\epsilon r}`$ for a small $`\epsilon`$. $`\square`$

## 2. Averages

For $`a\in C_c^\infty(\mathcal C)`$ and $`R\ge1`$ put
```math
 I^i_R[a](y)=\int e^{DRr}(Rr)^{\gamma}a(X)\,u_i(RX,y)\,dX .
```
This is linear in $`a`$, and $`I_{tR}[a]=I_R[a^{(t)}]`$ with $`a^{(t)}(X)=t^{-d}a(X/t)`$. Write $`|a|_k`$ for the largest derivative of $`a`$ up to the order $`k`$.

**Orders.** A family $`Z_R[a]`$ of functions of $`y`$, linear in $`a`$, *has order $`\sigma`$ with $`k`$ derivatives* if for every compact $`K\subset\mathcal C`$ and every $`\kappa>0`$ there are $`w>0`$ and $`C`$ with
```math
 \|e^{w|y|}Z_R[a]\|\le C\,|a|_k\,R^{\sigma+\kappa}\qquad\text{for }R\ge1\text{ and all }a\text{ supported in }K .
```
A power of $`\log R`$, a polynomial in $`y`$ and a smooth factor of $`a`$ do not change this. $`Z_R[\partial a]`$ needs one derivative more. The number $`k`$ may depend on $`K`$, and $`\sigma`$ may not. An order *on* $`K`$ is the same bound for one $`K`$. By Lemma 2, $`I^i`$ has some order on each $`K`$ with $`k=0`$. This first order depends on $`K`$, because $`\gamma`$ is unbounded near the boundary of $`\mathcal C`$.

**Lemma 3 (the equation of the averages).** *Put $`\delta a=\operatorname{div}(\hat xa)`$ with $`\hat x=X/r`$. For every $`H`$:*
```math
 TI^i_R[a]=\frac DRI^i_R[\delta a]+\frac1{2R^2}I^i_R[\mathcal G_{\log R}a]-\sum_{h=1}^{H}\frac1{R^{h+1}}I^i_R[M_ha]
 +\sum_{i',k}R^kI^{i'}_R[S_{ii'k}a]+E_R[a] .                                                                                  \tag{4}
```
*Here $`\mathcal G_la=(e^lr)^{-\gamma}\Delta\big((e^lr)^\gamma a\big)`$ is of second order with coefficients that are smooth in $`X`$ and polynomials in $`l`$. In $`I[M_ha]`$ and $`I[S_{ii'k}a]`$ the powers of $`y`$ stand in front of the average. On each $`K`$, $`E_R`$ has any given negative order if $`H`$ is large.*

*Proof.* Test (1) with $`\rho(X)\eta(y)`$, where $`\rho`$ is the weight in $`I_R`$. All derivatives in $`X`$ fall on $`\rho`$. For $`b=(Rr)^\gamma a`$,
```math
 \big(\tfrac1{2R^2}\Delta-\tfrac12D^2-\tfrac1RM_0\big)(e^{DRr}b)=e^{DRr}\Big(\tfrac1R\big(D\operatorname{div}(\hat xb)-\tfrac{D(d-1)}{2r}b-M_0b\big)+\tfrac1{2R^2}\Delta b\Big) ,
```
and $`D\gamma/r=D(d-1)/2r+M_0`$ turns the first bracket into $`(Rr)^\gamma D\,\delta a`$. $`E_R`$ contains the rest of the expansion of $`V`$ at $`(RX,y)`$. For all $`y`$ it is at most
```math
 C\Big(\frac{1+|y|}{Rr}\Big)^{H+1}\sum_{i,z}\Big(1+\frac1{|Rx_i-z|}\Big) ,
```
where $`z`$ runs over the nuclei and the electrons that stay. For $`|y|<c\,Rr`$ the remainder of the series is at most $`C(1+|y|)^{H+1}(Rr)^{-H-2}`$. The one in $`1+|y|`$ is needed because the nuclei are at fixed points away from the origin. This is smaller than the displayed bound. For $`|y|\ge c\,Rr`$ the energy $`V`$ and every term of the series that is taken away are at most the displayed bound, each by itself. By the Cauchy–Schwarz inequality in $`X`$, $`E_R[a](y)`$ is at most the norm of $`e^{DRr}u_i(RX,y)`$ over the support of $`a`$ times the norm of $`a`$ with this factor. Hardy's inequality for the test function, $`\int a^2|Rx_i-z|^{-2}dX\le4R^{-2}\int|\nabla a|^2`$, bounds the second norm by $`C|a|_1(1+|y|)^{H+1}R^{-H-1}`$. The first one has a polynomial bound with a weight in $`y`$ by Lemma 2. So $`E_R`$ has the order $`B-H-1`$ on $`K`$ with one derivative, for a number $`B`$ that depends on $`K`$ and not on $`H`$, and no gradient of $`u_i`$ is needed. If $`I^i`$ has an order $`\sigma`$ on every $`K`$, then $`E_R`$ has the order $`\sigma-H-2`$ on every $`K`$, because it is the sum of the next terms of (4) and of $`E_R`$ for a larger $`H`$. The averages are in $`H^1`$ and solve a weak equation with a source in $`L^2`$, so they are in $`H^2`$. $`\square`$

**Three rules.**

*(Q)* If $`TZ`$ has order $`\sigma`$ and $`Z`$ has some order, then $`QZ`$ has order $`\sigma`$, with the same $`k`$. This is [Lemma 2 for the electrons that stay](staying-electrons.md#statement). It costs a little weight and no power of $`R`$.

*(P)* Let $`Z_{tR}[a]=Z_R[a^{(t)}]`$ and let $`PZ_R[\delta a]`$ have order $`\sigma`$ with $`k`$ derivatives. If $`\sigma\ge0`$, then $`PZ`$ has order $`\sigma`$. If $`\sigma<0`$, then $`A[a]=\lim PZ_R[a]`$ exists, $`PZ-A`$ has order $`\sigma`$, and $`A[a^{(t)}]=A[a]`$, $`A[\delta a]=0`$. Indeed $`a^{(t)}-a=\delta c`$ with $`c`$ supported in a slightly larger compact set and $`|c|_k\le C|a|_k`$ for $`1\le t\le2`$, because along each ray both functions have the same integral with $`r^{d-1}dr`$. So $`PZ_{tR}[a]-PZ_R[a]`$ has order $`\sigma`$, and one sums over $`R,2R,4R,\ldots`$.

*(E)* Let $`p(l)=\sum_{j\le n}l^jv_j`$ be a polynomial with values in a finite-dimensional space of functions with exponential weights, let $`z_R`$ be localized functions in $`H^2`$ and let $`Tz_R-p(\log R)`$ tend to zero with an exponential weight, faster than some negative power of $`R`$. Then each $`v_j`$ is $`Tz`$ for a localized $`z\perp W`$. Indeed the $`n`$-th difference of $`p`$ in $`l`$ is $`n!\,v_n`$. So $`v_n`$ is a limit of $`Tz'`$ with $`z'\perp W`$, in $`L^2`$ with an exponential weight. By (Q) these $`z'`$ are a Cauchy sequence in $`L^2`$ with a smaller weight. The bound $`\|e^{w|y|}z\|_{H^2}\le C(\|e^{w|y|}Tz\|+\|e^{w|y|}z\|)`$, which holds because the Coulomb energy is bounded relative to $`\Delta`$ with an arbitrarily small constant, makes them converge in $`H^2`$ with this weight. The equation holds for the limit in the weak sense, so $`v_n=Tz`$ with $`z\perp W`$. Subtract $`l^nz`$ and continue with $`n-1`$.

## 3. The recursion

Induct on the grade, and for one $`i`$ on $`J`$. Write $`I=I^i`$, $`g=g_i`$, $`F_s=F_{i,s}`$. For smooth $`F_s`$ let
```math
 S_J(R)[a]=\sum_{s<J}\int a(X)(Rr)^{g-s}F_s(\log Rr,X)\,dX ,\qquad Z^J=I-S_J .
```

> **Claim.** *There are $`F_s`$, $`s<J`$, that solve (3) up to the order $`J-1`$, such that $`Z^J`$ has order $`g-J`$, $`TZ^J`$ has order $`g-J`$, and the equations of the order $`J`$ can be solved.*

**The size.** Let $`K'`$ contain a neighbourhood of $`K`$. By Lemma 2, $`I`$ has some order $`\sigma`$ on $`K'`$. If $`\sigma>g`$, then by (4) and the induction on the grade $`TI`$ has order $`\sigma-1`$ or $`g-1`$. So $`QI`$ has this order by (Q). The projection of (4) on $`W`$ says that $`PI[\delta a]`$ has order $`\sigma-1`$ or $`g`$, and (P) gives the larger one of $`\sigma-1`$ and $`g`$ for $`PI`$. Only (P) makes the compact set smaller, by as little as one likes. So after finitely many steps $`I`$ has order $`g`$ on $`K`$. As $`K`$ is arbitrary, $`I`$ has order $`g`$. This is the case $`J=0`$.

**One step.** Let $`\tau=g-J`$. Integration by parts moves the operators in (4) from $`a`$ to the smooth functions in $`S_J`$ and turns (4) for $`S_J`$ into the left side of (3). So (3) below the order $`J`$ gives
```math
 TZ^J_R[a]=-\int a(X)(Rr)^\tau G(\log Rr,X)\,dX+\text{order }\tau-1 ,                                                         \tag{5}
```
where $`N r^{\tau}G(\log r,X)`$ is the sum of all terms of (3) of order $`J`$ without $`T\Phi_J`$. Divide by $`R^\tau`$. The right side becomes a polynomial in $`\log R`$, and (E) shows that its coefficients are in the range of $`T`$. So far the coefficients are integrated against $`a`$. The values of $`G`$ lie in a finite-dimensional space $`\mathcal V`$ of functions with exponential weights. Its part in the range of $`T`$ is a subspace of a finite-dimensional space, so it is closed. Let $`a`$ concentrate at a point. As $`G`$ is continuous in $`X`$, its values are in the range too, and there is a unique $`F^Q_J`$ with values orthogonal to $`W`$ and $`TF^Q_J=-G`$. The inverse of $`T`$ on the range in $`\mathcal V`$ is a linear map between finite-dimensional spaces. So $`F^Q_J`$ has the same coefficients in $`X`$ as $`G`$.

The projection of (3) for the order $`J+1`$ on $`W`$ is an equation for $`F^P_J=PF_J`$. With the choice of $`\gamma`$ it says
```math
 D(\partial_l+\tau)F_J^P=-PG' ,
```
where $`G'`$ contains $`F_s`$ with $`s<J`$ and $`F_J^Q`$. For $`\tau\ne0`$ it has exactly one polynomial solution. For $`\tau=0`$ it has one up to a function $`A(X)`$ with values in $`W`$ that is homogeneous of degree zero. Take $`A=0`$ first and let $`Z'=Z^J-\int a\,(Rr)^\tau F_J(\log Rr,X)dX`$. Then $`TZ'`$ has order $`\tau-1`$ by (5), so $`QZ'`$ has order $`\tau-1`$ by (Q). By the choice of $`F_J^P`$ the projection of (4) says that $`PZ'[\delta a]`$ has order $`\tau-1`$. So by (P):

- if $`\tau\ge1`$, then $`PZ'`$ has order $`\tau-1`$.
- if $`\tau\le0`$, then $`PZ'-A[\cdot]`$ has order $`\tau-1`$ for a functional $`A`$. If $`\tau<0`$, then $`A=0`$, because $`Z'`$ has the negative order $`\tau`$. If $`\tau=0`$, then $`A[a]=\int a(X)A(X)dX`$ with a smooth function $`A`$ by section 4. Add it to $`F_J`$.

This proves the claim for $`J+1`$. One step costs two derivatives of $`a`$, so $`Z^J`$ has order $`g-J`$ with $`k_0+2J`$ derivatives.

**The five additions.** *Zeros and symmetry.* By the claim $`Z^{J+1}`$ and $`TZ^{J+1}`$ have a lower order than the term of order $`J`$. So a difference in $`\log R`$ as in (E) writes each coefficient of $`F_J`$, integrated against $`a`$, as a limit in weighted $`H^2`$ of combinations of averages of $`u_i`$ and of earlier coefficients. Averages keep a zero and a symmetry. Both are closed conditions in $`H^2`$: functions in $`H^2`$ have traces at $`y_j=p`$, and these depend continuously on the function. So the integrated coefficients keep them. The functions of $`y`$ in $`F_J`$ are chosen as a basis of the span of the integrated coefficients, so they keep them as well. This span is a finite-dimensional space of classes in $`L^2`$, where functions that agree almost everywhere are one element. Fix one function for each element of the basis. The basis is independent in $`L^2`$, so two combinations that agree almost everywhere have the same coefficients. Hence every equation for $`F_J`$ is an equation for its coefficients, and it holds for all $`l`$, all $`X`$ and all $`y`$ with the chosen functions. *First coefficient.* If all lower expansions vanish, then $`G=0`$ and $`G'=0`$ for $`J\le g`$ by induction on $`J`$. So $`F_J=0`$ for $`\tau>0`$, and for $`\tau=0`$ only $`A`$ is left. Its coefficients are free of $`l`$, so $`F_g(l,X)=F_g(0,X)`$ as functions of $`y`$, at every point. *Faster decay gives zero.* If $`u_i`$ has a better rate over $`\mathcal C'`$, then $`I_R[a]`$ is exponentially small for $`a`$ supported in $`\mathcal C'`$. So all $`F_s`$ vanish there by the claim. *Relations.* If $`T_j`$ has the degree $`k_j`$, the relation gives $`\sum_jR^{k_j}I^{i_j}_R[T_ja]=0`$ for all $`a`$. Insert the claim. The terms of each order are a power of $`R`$ times a polynomial in $`\log R`$, and by induction on the order this polynomial tends to zero. So it is zero, for every $`a`$ and hence at every $`X`$. *Averages.* This is the claim.

## 4. The free function is smooth

Let $`w`$ be in $`W`$ and $`p_R(X)=e^{DRr}(Rr)^\gamma\int\chi_0(y/Rr)\bar w(y)u_i(RX,y)dy`$ with a smooth radial cutoff $`\chi_0`$ to $`|y|\le aRr`$. By (2) the cutoff changes $`\langle w,I_R[a]\rangle=\int a\,p_R`$ only by an exponentially small part, and it commutes with the $`L_{ab}`$. Section 3 gives a functional $`A`$ on $`C_c^\infty(\mathcal C)`$ and smooth functions $`s_R`$ with all derivatives at most $`CR^{B}`$ on compact sets such that
```math
 \Big|A[a]-\int a\,(p_R-s_R)\Big|\le C|a|_kR^{-1/2},\qquad A[a^{(t)}]=A[a] .                                                 \tag{6}
```
Fix $`\theta\in C_c^\infty(1,2)`$ with integral one and replace $`p_R-s_R`$ by its average over dilations, $`q_R(X)=\int\theta(t)(p_R-s_R)(tX)\,dt`$. This leaves (6) as it is, because $`A`$ does not change under dilations. Now $`X\cdot\nabla q_R`$ is an integral of the same kind with $`-(t\theta)'`$ in place of $`\theta`$. With the $`L_{ab}`$ these derivatives span all derivatives. By Lemma 2 each derivative of $`q_R`$ of any order is in $`L^2`$ on compact sets, with the norm at most $`C R^{B}`$, where $`B`$ does not depend on the order.

Take $`\chi\in C_c^\infty(\mathcal C)`$ and $`a=\chi e^{i\xi\cdot X}`$. Integration by parts and (6) give for every $`M`$
```math
 |A[\chi e^{i\xi\cdot X}]|\le C_M|\xi|^{-M}R^B+C(1+|\xi|)^kR^{-1/2}\qquad\text{for all }R\ge1 .
```
Choose $`R=|\xi|^{2(k+M')}`$ and then $`M`$ large. So the left side decays faster than $`|\xi|^{-M'}`$ for every $`M'`$, and $`A[\chi a]=\int aA_\chi`$ with the smooth function whose Fourier transform this is. The functions $`A_\chi`$ fit together to one smooth function on $`\mathcal C`$, homogeneous of degree zero. $`\square`$

It remains to show the converse in *Faster decay*: if all expansions up to a grade vanish, then the solutions decay faster. This is the page on [an expansion that is zero](zero-expansion.md).

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| Statement | `Analysis/Multipoles`, `SmoothSymbols`, `TagExponent` |
| §1, Lemma 1 | `Analysis/ConeLocalization`, `LeavingRotations`, `TurnEstimate` |
| §1, Lemma 2 | `Analysis/ConeBarrier`, `PolynomialWeight`, `ConeBarrierEstimate`, `ConeDifferences`, `SystemWeight`, `SystemBounds` |
| §2 | `Analysis/ConeAverages`, `AverageBounds`, `ConeFamily`, `ExpansionWeight`, `Orders`, `ConeTests` |
| §3 | `Analysis/Recursion`, `Expansions`, `Series`, `SeriesCoefficients`, `SystemExpansion` |
| §3, the five additions | `Analysis/SystemRegular`, `LeadingCoefficient`, `FasterDecay`, `SystemRelations`, with `SystemEquation` and `SystemTerms` for (3) |
| §4 | `Analysis/WaveDecay`, `WaveLimits`, `SmoothLimits`, `SmoothComponents` |

The derivatives $`L_{ab}`$ of this page are difference quotients along rotations in Lean. The statement is `ConeExpansion` in `Statements/Expansion.lean`, and the proof is `coneExpansion` in `Proofs/ConeExpansion.lean`. The definitions are in `ConeExpansions.lean`.
