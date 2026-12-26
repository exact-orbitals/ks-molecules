# A condition at all levels holds on the continuum

If functions with compact support and functions with an exponential weight show nothing at any level of one electron, they show nothing at all. The zero of the last electron has passed to [all levels](all-levels.md). This page carries what is known at the levels to all of $`L^2`$. The notation is that of the [overview](README.md#notation).

## Statement

For a level $`b`$ of $`h`$ let $`P_b`$ be the projection onto its eigenspace.

> **Theorem.** Let $`g_1,\dots,g_M\in L^2(\mathbb R^3)`$ have compact support, and let $`e^{\kappa|x|}f_i\in L^2(\mathbb R^3)`$ for some $`\kappa>0`$. If $`\sum_i\langle g_i,P_bf_i\rangle=0`$ for every level $`b<0`$, then $`\sum_i\langle g_i,f_i\rangle=0`$.

The single products need not vanish.

**The idea.** For one nucleus and one angular momentum the regular radial solution is entire in the energy $`E`$. The condition at the levels says that a function of $`E`$, analytic near $`E=0`$, vanishes at the points $`-Z^2/2n^2`$, which accumulate at $`E=0`$. So it vanishes identically. For several nuclei the variables do not separate. The proof replaces the radial solution by the analytic continuation of the resolvent around $`E=0`$. The attraction $`-Z/|x|`$ at infinity is essential: the theorem is false for potentials with finitely many levels. It enters in the third row of the table for Lemma 1.

The proof uses the operator $`h_q`$ on a [complex contour](contours.md) with the notation and Lemmas 1 to 5 of that page. The lemmas here have the numbers 6 to 9. $`k=\sqrt{2E}`$.

## 1. No eigenvalue at or above zero

**Lemma 6.** *Let $`E\ge0`$ and let $`\psi\in L^2`$ solve $`h\psi=E\psi`$. Then $`\psi=0`$.*

*Proof.* As in the proof for the [levels](one-electron.md#2-the-inverse-of-hc), $`\psi\in H^2`$. By Lemma 4 of the last page $`\psi`$ is analytic off the nuclei. The complement of the nuclei is connected. So it is enough to show that $`\psi=0`$ for $`|x|>R`$ and some $`R`$.

Let $`v=r\psi(r\omega)`$ and $`w=2(U-E)`$, so $`v''=(w+r^{-2}\Lambda)v`$. Norms and real inner products are those of $`L^2(S^2)`$, and primes are derivatives in $`r`$. Put
```math
 A=\|v\|^2,\quad B=\|v'\|^2,\quad C=\langle v,\Lambda v\rangle,\quad D=\langle v,v'\rangle,\quad P=\langle v,wv\rangle,\quad Q=\langle v,w'v\rangle .
```
Then $`A'=2D`$, $`D'=B+C/r^2+P`$ and $`B'=C'/r^2+P'-Q`$. As $`\psi\in H^1`$, the functions $`A,B,C/r^2`$ are integrable over $`r>R`$, and so are $`P`$ and $`D/r`$. Moreover $`P\le0`$. As $`U=-Z/r+O(r^{-2})`$ with the corresponding derivative, and $`E\ge0`$, there is $`c>0`$ with
```math
 \tfrac32w+rw'\le-\tfrac cr,\qquad w+\tfrac r2w'\le-\tfrac cr\qquad(r>R).
```

*The first function.* Let $`F=B-C/r^2-P-\frac12D/r`$. Then
```math
 (rF)'=\tfrac12B+\tfrac12C/r^2-\tfrac32P-rQ\ge0 .
```
If $`F(r_0)>0`$ for some $`r_0`$, then $`F\ge r_0F(r_0)/r`$ for $`r>r_0`$, and $`F`$ is not integrable. So $`F\le0`$.

*The second function.* For $`m\in\mathbb N`$ let $`B_m=\|v'+\frac mrv\|^2=B+2mD/r+m^2A/r^2`$ and
```math
 H_m=B_m+\big(m(m+1)A-C\big)/r^2-P-\gamma A,\qquad \gamma=a\,r^{-3/2} ,
```
with a small $`a>0`$. The derivative of $`r^{2m+2}H_m`$ is $`2r^{2m+1}`$ times
```math
 (2m+1)B_m-r\gamma\big(D+\tfrac mrA\big)-P-\tfrac r2Q-\tfrac14\gamma A .
```
The second term is at most $`r\gamma\sqrt{AB_m}\le\frac12B_m+\frac{a^2}{2r}A`$, and $`-P-\frac r2Q\ge\frac crA`$. For $`a`$ small compared to $`c`$ and one, and $`r\ge1`$, the derivative is not negative.

*The contradiction.* Suppose $`A(r_1)>0`$ for some $`r_1>R`$. As $`B_m\ge0`$ and $`P\le0`$, there is $`m`$ with $`H_m(r_1)>0`$, and then $`H_m(r)>0`$ for all $`r\ge r_1`$. The function $`A\ge0`$ is integrable, so $`A/r`$ does not increase strictly on any half line. So there are arbitrarily large $`r`$ with $`(A/r)'\le0`$, that is $`2rD\le A`$. At such a point
```math
 H_m-F=\big(2m+\tfrac12\big)\frac Dr+m(2m+1)\frac A{r^2}-\gamma A\le\Big(\frac{m(2m+1)+m+\frac14}{r^2}-\gamma\Big)A ,
```
and this is not positive for large $`r`$. So $`0<H_m(r)\le F(r)\le0`$, which is impossible. Hence $`A=0`$ for $`r>R`$. $`\square`$

This argument is the one of Fournais and Skibsted, *Zero energy asymptotics of the resolvent for a class of slowly decaying potentials* ([arXiv:math-ph/0306051](https://arxiv.org/abs/math-ph/0306051)), Section 2, for this potential.

## 2. Uniform bounds near the energy zero

In the rest of the page $`R_0`$ is so large that all $`g_i`$ are supported in $`\{|x|<R_0\}`$. Let $`\theta_1<\theta_2<\dots<\theta_J=\frac\pi2+\delta`$ with steps at most $`\pi/4`$, and let $`q_j`$ be an admissible contour with $`\theta_\infty=\theta_j`$. Let $`q_0(\rho)=\rho`$. Put
```math
S_j=\{E:\ \theta_1-2\theta_j\le\arg E\le\pi-\theta_1-2\theta_j\}\quad(j\ge1),\qquad S_0=\{\theta_1\le\arg E\le\pi-\theta_1\}.
```
For $`j\ge1`$, (P) holds on $`S_j`$ when $`|E|`$ is small enough, because $`\theta=\theta_j`$ outside a bounded set. Consecutive $`S_j`$ overlap in sectors.

**Lemma 7 (uniform bounds).** *For each $`j\ge1`$ there are $`\kappa_j,C_j`$ such that $`h_{q_j}-E`$ is invertible for $`E\in S_j`$, $`0<|E|\le\kappa_j`$, and*
```math
\|(h_{q_j}-E)^{-1}s\|_X\le C_j\|\rho^{1/2}s\|_{L^2}.
```

The proof is by induction on $`j`$. For $`j\ge1`$ the step to $`j+1`$ is direct, with explicit constants. The first step starts from the real axis and uses Lemma 6.

**An identity.** Let $`q=q_{j+1}`$, and let $`E_\ast\in S_j\cap S_{j+1}`$ be small, with $`|E_\ast|\le\kappa_j`$ if $`j\ge1`$. Let $`g'`$ be a function in $`L^2(B)`$, or $`g'=s'_q`$ with $`s'\in\mathcal G_3`$. By Lemma 3 and the case $`j`$, $`y=(h_q-E_\ast)^{-1}g'`$ exists. For $`j=0`$ the case $`j`$ is the real axis, where $`E_\ast`$ is not in the spectrum. Let $`E\in S_{j+1}`$, $`E\ne0`$ small, $`v\in X`$ and $`(h_q-E)v=s`$. The form is symmetric, so
```math
\iint g'v\,q'=a_q^{E_\ast}(v,y)=a_q^E(y,v)+(E-E_\ast)\iint yv\,q'=\iint ys\,q'+(E-E_\ast)\iint yv\,q' . \tag{1}
```
Let $`R'=\max(R_1,\varepsilon_0^{-2})`$ and $`\mu=\log\max(1,\rho/R')`$. Then $`\mu=0`$ on $`B`$ and $`|\mu'|\le\varepsilon_0\rho^{-1/2}`$. Since $`\rho\le R'e^\mu`$, Lemma 1 at $`E_\ast`$ with this weight gives
```math
\|\rho^{1/2}y\|\le R'\,\|\rho^{-1/2}e^\mu y\|\le C\big(\|e^\mu\rho^{1/2}g'\|+\|y\|_{L^2(B)}\big). \tag{2}
```
The first norm on the right is finite in both cases, because $`\rho^{3/2-m}`$ is in $`L^2`$ at infinity for $`m\ge3`$.

*Proof of Lemma 7.* **From $`j\ge1`$ to $`j+1`$.** Let $`g'\in L^2(B)`$. This source lies where $`q_j=q_{j+1}`$. By Lemma 3, $`y`$ agrees on $`B`$ with the solution for $`q_j`$. The bound for $`j`$ gives $`\|y\|_{L^2(B)}\le C\|g'\|`$, uniformly in $`E_\ast`$. Take the supremum over $`\|g'\|\le1`$ in (1), with (2) and $`|q'|\ge1`$:
```math
\|v\|_{L^2(B)}\le C_2\big(\|\rho^{1/2}s\|+(|E|+|E_\ast|)\|v\|_X\big) .
```
Lemma 1 says $`\|v\|_X\le C_1(\|\rho^{1/2}s\|+\|v\|_{L^2(B)})`$. Fix one $`E_\ast`$ with $`4C_1C_2|E_\ast|\le1`$ and put $`\kappa_{j+1}=|E_\ast|`$. For $`|E|\le\kappa_{j+1}`$ this gives $`\|v\|_X\le2C_1(1+C_2)\|\rho^{1/2}s\|`$. So $`h_q-E`$ is injective. It has index zero, so it is invertible, with this bound.

**From $`j=0`$ to $`1`$.** Let $`q=q_1`$.

*Compactness.* Let $`E_n\to0`$ satisfy (P), and let $`v_n\in X`$ with $`\|v_n\|_X=1`$ and $`\|\rho^{1/2}s_n\|\to0`$, where $`s_n=(h_q-E_n)v_n`$. Then $`\iint s'_q\,v_n\,q'`$ does not tend to zero for some $`s'\in\mathcal G_3`$. Indeed, a subsequence converges in $`L^2`$ on every bounded set to some $`u`$, and $`\rho^{-1/2}u\in L^2`$. This is [local compactness](ground-states.md#2-local-compactness) for the functions $`v_n/\rho`$ times a cutoff, which are bounded in $`H^1(\mathbb R^3)`$ by Hardy's inequality. If all these integrals tend to zero, then $`\iint s'_q\,u\,q'=0`$ for all $`s'\in\mathcal G_3`$, because $`\rho^{1/2}s'_q\in L^2`$. So $`u=0`$ by the [density](contours.md#3-another-contour) of these functions, and $`\|v_n\|_{L^2(B)}\to0`$ for the subsequence. This contradicts Lemma 1.

*The solutions at $`it`$.* Let $`s'\in\mathcal G_3`$ and $`y_t=(h_q-it)^{-1}s'_q`$ for small $`t>0`$. Then $`t\|y_t\|_X\to0`$ as $`t\downarrow0`$. Otherwise $`t_n\|y_{t_n}\|_X\ge c>0`$ for some $`t_n\downarrow0`$. Let $`v_n=y_{t_n}/\|y_{t_n}\|_X`$. Its source is $`s'_q/\|y_{t_n}\|_X`$, which is at most $`t_n|s'_q|/c`$. By Lemma 3 with the real axis, for all $`s''\in\mathcal G_3`$
```math
\Big|\iint s''_q\,v_n\,q'\Big|\le\frac{t_n}c\,\Big|\iint s''\,(h-it_n)^{-1}s'\Big|\to0 ,
```
because zero is not an eigenvalue of $`h`$ by Lemma 6. This contradicts the compactness. By (2) also $`t\|\rho^{1/2}y_t\|\to0`$.

*The bound.* Suppose the claim fails for $`j=1`$. Then there are $`E_n\to0`$ in $`S_1`$ and $`v_n`$ with $`\|v_n\|_X=1`$ and $`\|\rho^{1/2}s_n\|\to0`$, $`s_n=(h_q-E_n)v_n`$. Take $`E_\ast=it`$ and $`g'=s'_q`$ in (1). Let first $`n\to\infty`$ with $`t`$ fixed, then $`t\to0`$. The first term on the right tends to zero for each $`t`$, and the upper limit of the second is at most $`Ct\|\rho^{1/2}y_t\|`$. So $`\iint s'_q\,v_n\,q'\to0`$ for every $`s'\in\mathcal G_3`$, against the compactness. Hence the bound holds, $`h_q-E`$ is injective, and with index zero it is invertible. $`\square`$

## 3. The continued solution

Let $`\kappa_0=\min\kappa_j`$ and $`0<|E|\le\kappa_0`$. Let $`g`$ be one of the functions $`g_i`$ of the theorem. For real $`x`$ define $`v_E(x)`$ by the solution with source $`rg`$ for any contour that has $`\theta=0`$ near $`\rho=|x|`$ and $`\theta_\infty=\theta_j`$, where $`E\in S_j`$. By Lemma 3 the value does not depend on the contour or on $`j`$. On every ball it is analytic in $`E`$ with values in $`L^2`$, and for $`0<\arg E<\pi`$ it is $`r\,(h-E)^{-1}g`$.

**Lemma 8 (growth).** For $`E\in\bigcup_{j\ge1}S_j`$, $`|E|`$ small: $`\big\|e^{-C(\sqrt{|x|}+|k||x|)}v_E\big\|_{L^2}\le C`$.

*Proof.* Let $`K_2=e^{2\pi/\eta}`$, so an admissible contour can turn from $`\theta_1`$ to any $`\theta_j`$ within $`[\rho',K_2\rho']`$. Let $`q^{(1)}`$ do this with $`\rho'=\rho_*=\varepsilon_1/(K_2|E|)`$ and $`q^{(2)}`$ with $`\rho'=\rho_*/(K_1^2K_2)`$. Both have turned by $`\rho=\varepsilon_1/|E|`$, so they satisfy (P), and for small $`|E|`$ they start to turn beyond $`R_1`$. On $`B`$ their solutions agree with the one for $`q_j`$, so by Lemmas 7 and 1 they are bounded in $`X`$ uniformly in $`E`$. If $`2K_1R_0\le|x|\le\rho_*/K_1`$, then $`q^{(1)}`$ has a plateau around $`|x|`$. If $`|x|\ge\rho_*/K_1`$, then $`q^{(2)}`$ has one. On a plateau around $`|x|`$ the norm in $`L^2`$ is at most $`C\sqrt{|x|}`$ times the norm in $`X`$. So Lemma 5 with $`\alpha'=0`$ and gluing give the bound. For $`|x|\le2K_1R_0`$ repeat the construction with $`2K_1R_0`$ in place of $`R_0`$, for which the contours are real there. $`\square`$

The function
```math
\varphi_i(E)=\int v_{E}\,f_i\,\frac{dx}{|x|}\qquad(g=g_i)
```
therefore exists for small $`|E|`$. It is a locally uniform limit of the integrals over balls, so it is analytic, and it is bounded for $`\arg E\in[-\pi-\delta,\pi-3\theta_1]`$. For $`0<\arg E<\pi`$ it is $`\int g_i\,(h-E)^{-1}f_i`$, because the resolvent is symmetric for the bilinear product.

## 4. The two sheets

**Lemma 9 (two sheets).** Let $`E=|E|e^{i(\pi-\delta)}`$ as a complex number, and let $`v_E^a,v_E^b`$ be the solutions for the arguments $`\pi-\delta`$ and $`-\pi-\delta`$. Let $`f`$ be the function $`f_i`$ that belongs to $`g`$. Then $`\int(v_E^a-v_E^b)f\,dx/|x|=O(e^{-c/|k|})`$ as $`E\to0`$.

*Proof.* For the argument $`\pi-\delta`$ use $`q_1`$: $`2\theta_1+\pi-\delta\le\pi-\theta_1`$ since $`3\theta_1\le\delta`$. For $`-\pi-\delta`$ use $`q^{(1)}`$ of Lemma 8 with $`j=J`$: $`2\theta_J-\pi-\delta=\delta\in[\theta_1,\pi-\theta_1]`$. The two contours agree for $`\rho\le\rho_*`$, and $`E`$ is the same number. So $`z=v^a-v^b`$ satisfies $`a^E(w,z)=0`$ for all $`w`$ supported in $`\rho<\rho_*`$, and $`\|z\|_X\le C`$ on this set.

Let $`w'`$ be supported in $`\rho\le\rho_*/4`$, $`y=(h_{q_1}-E)^{-1}w'`$. By Lemmas 1 and 7, $`\|e^{\varepsilon_0\sqrt\rho}y\|_X\le C\|e^{\varepsilon_0\sqrt\rho}\rho^{1/2}w'\|`$. Let $`\chi=1`$ for $`\rho\le\rho_*/2`$, $`\chi=0`$ for $`\rho\ge\frac34\rho_*`$, $`|\chi'|\le C/\rho_*`$. Then
```math
\iint w'zq'=a^E(\chi z,y)-a^E(z,\chi y)=\iint\frac{\chi'}{2q'}\,(z\,\partial_\rho y-y\,\partial_\rho z)=O\big(e^{-\varepsilon_0\sqrt{\rho_*/2}}\big)\,\|e^{\varepsilon_0\sqrt\rho}\rho^{1/2}w'\| .
```
By duality $`\|e^{-\varepsilon_0\sqrt\rho}\rho^{-1/2}z\|_{L^2(\rho<\rho_*/4)}=O(e^{-\varepsilon_0\sqrt{\rho_*/2}})`$. Now split the integral over real $`x`$ at $`2K_1R_0`$ and $`\sqrt{\rho_*}`$.

- For $`2K_1R_0\le|x|\le\sqrt{\rho_*}`$ Lemma 5 moves the bound for $`z`$ to the real axis. It costs a factor of at most $`e^{C\rho_*^{1/4}}`$, because $`|k||x|\le C\sqrt{|x|}`$ there. So this part is $`O(e^{-c\sqrt{\rho_*}})`$.
- For $`|x|\le2K_1R_0`$ make the whole comparison of the two contours with $`2K_1R_0`$ in place of $`R_0`$.
- For $`|x|\ge\sqrt{\rho_*}`$ use Lemma 8 for each of the two solutions. For small $`|k|`$ the growth is at most $`Ce^{\kappa|x|/2}`$, and $`e^{\kappa|x|}f\in L^2`$. So this part is $`O(e^{-\kappa\sqrt{\rho_*}/4})`$.

Finally $`\sqrt{\rho_*}=c'/|k|`$. $`\square`$

## 5. Proof of the theorem

**A half plane.** *A bounded function $`f`$, holomorphic for $`\operatorname{Re}z>0`$, $`|z|>1`$ and continuous up to the boundary, with $`|f|\le Ce^{-c|z|}`$ for $`\operatorname{Re}z=0`$, is zero.* For $`1\le|z|\le R`$ put
```math
 F_R=z\log(R/z)-4z+2z^2/R-\log R .
```
On the unit half circle $`\operatorname{Re}F_R`$ is bounded above, uniformly in $`R`$. For $`\operatorname{Re}z=0`$ it is at most $`\frac\pi2|z|`$. For $`z=Re^{it}`$ it is at most $`R(\frac\pi2-4\cos t+4\cos^2t-2)\le0`$. So $`|f|\,|e^{aF_R}|`$ is bounded uniformly in $`R`$ for a small $`a>0`$, by the maximum principle. At a real $`z>1`$ the number $`F_R(z)`$ tends to infinity with $`R`$. So $`f(z)=0`$, and $`f=0`$. $`\square`$

**Around the negative axis.** Replace $`g_i`$ by $`\bar g_i`$. Then the assumption is $`\sum_i\int g_i\,P_bf_i=0`$ for all levels. Let $`\varphi=\sum_i\varphi_i`$. The spectrum of $`h`$ below zero consists of the levels. The complex measure $`\mu(\cdot)=\sum_i\int g_i\,1_{(\cdot)}(h)f_i`$ is a combination of finite positive measures, by polarization. It vanishes on $`(-\infty,0)`$ by assumption, and
```math
\varphi(E)=\sum_i\int g_i\,(h-E)^{-1}f_i=\int_{[0,\infty)}\frac{d\mu(\lambda)}{\lambda-E}
```
is analytic for $`0<\arg E<2\pi`$, with $`|E\varphi(E)|\le\sum_i\|g_i\|\|f_i\|`$ where $`\mathrm{Re}\,E<0`$.

**All arguments.** Let $`\tilde\varphi`$ be the function $`\varphi`$ for the functions $`\bar g_i,\bar f_i`$. Then $`\varphi(E)=\overline{\tilde\varphi(\bar E)}`$. So section 3, applied to $`\bar g_i,\bar f_i`$, continues $`\varphi`$ from below through the positive axis with the same bounds as from above. Together with the bound for $`\mathrm{Re}\,E<0`$, the function $`k^2\varphi`$ of $`k`$ is analytic and bounded for
```math
-\tfrac\pi2-\tfrac\delta2\le\arg k\le\tfrac{3\pi}2+\tfrac\delta2,\qquad 0<|k|\le k_0 .
```

**The difference.** Let $`d(k)=k^2\big(\varphi(k)-\varphi(e^{i\pi}k)\big)`$ for $`|\arg k|\le\frac\pi2+\frac\delta2`$. It is analytic and bounded. On the edge $`\arg k=-\frac\pi2-\frac\delta2`$ the two arguments of $`E`$ are $`-\pi-\delta`$ and $`\pi-\delta`$, so $`d=O(e^{-c/|k|})`$ by Lemma 9. The other edge is the same for $`\bar g_i,\bar f_i`$. Put $`z=(k_0/k)^{\pi/(\pi+\delta)}`$. As a function of $`z`$, $`d`$ is bounded and holomorphic for $`\operatorname{Re}z>0`$, $`|z|>1`$. For $`\operatorname{Re}z=0`$ it is at most $`Ce^{-c|z|}`$, because $`1/|k|\ge|z|/k_0`$. So $`d=0`$.

**Conclusion.** For $`k>0`$, $`d(k)/k^2`$ is the jump of $`\varphi`$ across the positive axis, the limit of $`\varphi(E+i\epsilon)-\varphi(E-i\epsilon)`$ for $`\epsilon\downarrow0`$. On all of $`(0,\infty)`$ this limit exists, locally uniformly, and is real analytic in $`E`$, as shown next. It is zero near $`0`$, so it is zero on $`(0,\infty)`$. For $`0<a<b`$
```math
\int_a^b\big(\varphi(E+i\epsilon)-\varphi(E-i\epsilon)\big)\,dE=2i\int_{[0,\infty)}\Big(\arctan\frac{b-\lambda}\epsilon-\arctan\frac{a-\lambda}\epsilon\Big)\,d\mu(\lambda) .
```
The left side tends to zero for $`\epsilon\downarrow0`$, because the jump tends to zero uniformly on $`[a,b]`$. The bracket is at most $`\pi`$. It tends to $`\frac\pi2(\operatorname{sign}(b-\lambda)-\operatorname{sign}(a-\lambda))`$, and this function tends to $`\pi`$ for $`\lambda>0`$ and to zero for $`\lambda=0`$, when $`a\downarrow0`$ and $`b\to\infty`$. So $`\mu((0,\infty))=0`$. By Lemma 6 zero is not an eigenvalue, so $`\mu(\{0\})=0`$. On $`(-\infty,0)`$ the measure is zero by assumption. So $`\mu(\mathbb R)=\sum_i\int g_if_i`$ is zero.

**Positive energies.** Fix $`E_0>0`$ and a small $`\vartheta>0`$, and let $`q`$ be a contour with $`\theta=\vartheta`$ for $`\rho\ge2R_0`$. For $`E`$ near $`E_0`$ we have $`0<2\vartheta+\arg E<\pi`$, so $`h_q-E`$ is Fredholm of index zero by the coercive estimate. For $`\arg E>0`$ it is invertible, and for $`s,s'\in\mathcal G`$ Lemma 3 with the real axis gives $`\iint s'_q(h_q-E)^{-1}s_q\,q'=\iint s'(h-E)^{-1}s`$. By Lemma 6 $`E_0`$ is not an eigenvalue of $`h`$, so $`(i\epsilon)^m(h-E_0-i\epsilon)^{-1}\to0`$ strongly as $`\epsilon\downarrow0`$, for every $`m\ge1`$. Hence the leading coefficient of a pole of order $`m`$ of $`(h_q-E)^{-1}`$ at $`E_0`$ has zero matrix elements between the functions $`s'_q`$ and $`s_q`$. These are dense by Lemma 2, so the coefficient is zero. So there is no pole. Define $`v_E`$ as in section 3, now with $`\theta_\infty=\vartheta`$. For every $`R`$ the restriction of $`v_E`$ to $`\{|x|<R\}`$ is analytic near $`E_0`$ with values in $`L^2`$. For this take contours that are real for $`\rho\le R`$. By Lemma 3 the neighborhood of $`E_0`$ is the same for all $`R`$.

In Lemma 5 a rotation by $`\vartheta`$ takes at most $`1+C\vartheta\sqrt M`$ steps. So at real $`x`$ with $`|x|\ge2K_1R_0`$ the growth of $`v_E`$ is at most a power of $`|x|`$ times $`e^{C\vartheta(\sqrt{|x|}+|k||x|)}`$, with $`C`$ independent of $`\vartheta`$. For smaller $`|x|`$ take a contour that is real there, as in Lemma 8. For $`\vartheta`$ small, depending on $`E_0`$ and $`\kappa`$, the growth is at most $`Ce^{\kappa|x|/2}`$. So the integrals of $`v_Ef_i/|x|`$ over $`\{|x|<R\}`$ are analytic near $`E_0`$, and they converge uniformly for $`R\to\infty`$. Their limit is analytic. So $`\varphi`$ has a limit from above the axis near $`E_0`$, locally uniform and real analytic. The limit from below is its mirror image. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| Lemma 6 | `Analysis/ContinuumPhysicalFluxVanish`, `ContinuumPhysicalEigenAnalytic`, `ContinuumRealAnalyticUCP`, `ContinuumNoNonnegativeEigen` |
| Lemma 7, from $`j=0`$ to $`1`$ | `Analysis/ContinuumThresholdUnitCompact`, `ContinuumThresholdImaginaryScaled`, `ContinuumThresholdWeightedComparisonLimit`, `ContinuumThresholdUnitTwoEnergy`, `ContinuumFirstContourThreshold` |
| Lemma 7, from $`j`$ to $`j+1`$ | `Analysis/ContinuumThresholdComparisonBound`, `ContinuumThresholdNextEstimate`, `ContinuumMovingContourBound` |
| §3 | `Analysis/ContinuumSheetGridProfiles`, `ContinuumSheetPhysicalAgreement`, `ContinuumSheetExponentialEnvelope`, `ContinuumSheetScalarLimit` |
| Lemma 9, the comparison near the nuclei | `Analysis/ContinuumCutoffLocalComparison`, `ContinuumEdgeInnerBall` |
| Lemma 9, the integral over real $`x`$ | `Analysis/ContinuumEdgePairedLens`, `ContinuumEdgeOuterBall`, `ContinuumEdgeScalarBound`, `ContinuumSmallSheet` |
| §5, a half plane and the difference | `Proofs/HalfPlane`, `HalfStrip`, `SheetJump` |
| §5, the measure | `Analysis/ContinuumEnergyMeasure`, `ContinuumNegativeSpectrum`, `StieltjesInversion`, `ContinuumJump` |
| §5, positive energies | `Analysis/ContinuumPositiveBound`, `ContinuumPositiveContinuation` |

The statement is `Continuum` in `Statements/OneElectron.lean`, and the proof is `continuum` in `Proofs/Continuum.lean`. The other files `Analysis/Continuum…` hold steps of these. Lean writes the measure $`\mu`$ with the four positive measures of $`g_i\pm f_i`$ and $`g_i\pm if_i`$. For the way from below the axis it uses the symmetry of the pairing and exchanges $`f_i`$ and $`\bar g_i`$.
