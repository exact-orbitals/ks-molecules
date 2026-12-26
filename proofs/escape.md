# How electrons leave

Far from the nuclei a localized eigenvector is small. This page finds a cone of directions in which it is as large as possible: some electrons leave there, and the others stay. The notation is that of the [overview](README.md#notation).

## Statement

Let $`\Psi`$ be a localized eigenvector of $`H_n`$, $`n\ge1`$. *Escape data* of $`\Psi`$ are a number $`D>0`$, a number $`1\le m\le n`$ of electrons that leave, and a nonempty open set $`\mathcal V`$ of unit vectors of $`\mathbb R^{3m}`$ with nonzero distinct blocks. After a permutation of the electrons, $`X`$ are the positions of the first $`m`$ electrons, $`r=|X|`$, and $`y`$ are the positions of the other $`q=n-m`$. The data have three properties.

- *The rate.* $`e^{t|x|}\Psi\in L^2`$ for $`t<D`$, and $`e^{t|x_j|}\Psi\notin L^2`$ for $`t>D`$ and every electron $`j`$.
- *The weight.* For every compact $`K\subset\mathcal V`$ there is $`b>0`$ such that $`e^{(D-\epsilon)r+b|y|}\Psi\in L^2`$ over $`X/r\in K`$ for all $`\epsilon>0`$.
- *No better rate.* For every nonempty open $`\mathcal V'\subset\mathcal V`$ and all $`c,\epsilon>0`$ the function $`e^{(D+\epsilon)r}\Psi`$ is not in $`L^2`$ over $`X/r\in\mathcal V'`$, $`|y|<cr`$.

> **Theorem.** Every localized eigenvector has escape data.

The only identity in the proof is one for the gradient of a weight. The geometry is that of balls inside a convex set.

## The weighted identity

Let $`F`$ be a smooth real function on $`\mathbb R^{3n}`$, $`E`$ a real number, $`v\in H^2`$ with compact support, $`u=e^Fv`$, $`g=\nabla F`$ and $`\mathcal Au=g\cdot\nabla u+\frac12\Delta F\,u`$. Then
```math
 2\|\mathcal Au\|^2+\int F''[\nabla u,\nabla\bar u]+\int\big(F''[g,g]-\tfrac14\Delta^2F-g\cdot\nabla W\big)|u|^2
   =2\operatorname{Re}\langle e^F(H_n-E)v,\mathcal Au\rangle .                                      \tag{0}
```

*Proof.* The product rule gives $`e^F(H_n-E)v=-\frac12\Delta u+\mathcal Au+\varphi u`$ with $`\varphi=W-E-\frac12|g|^2`$. Take twice the real part of the inner product with $`\mathcal Au`$. The operator $`\mathcal A`$ is antisymmetric, so
```math
 2\operatorname{Re}\langle\varphi u,\mathcal Au\rangle=-\int g\cdot\nabla\varphi\,|u|^2=\int\big(F''[g,g]-g\cdot\nabla W\big)|u|^2 .
```
Two integrations by parts give $`-\operatorname{Re}\langle\Delta u,\mathcal Au\rangle=\int F''[\nabla u,\nabla\bar u]-\frac14\int\Delta^2F\,|u|^2`$. Both formulas hold for smooth $`u`$. They pass to $`u\in H^2`$, because Hardy's inequality bounds the integrals of $`|u|^2/|x_i-R_a|^2`$ and $`|u|^2/|x_i-x_j|^2`$. $`\square`$

## Setting

Let $`\Psi`$ be a localized eigenvector of $`H_n`$, $`n\ge1`$, with energy $`E`$. Write $`|\Psi|^2=\sum_\sigma|\Psi_\sigma|^2`$, which is invariant under permutations of the electrons. All norms contain the sum over the spins. The point $`x=(x_1,\dots,x_n)`$ has blocks $`x_i\in\mathbb R^3`$. A hat means the unit vector. Put
```math
 \mathcal K=\{\eta\in\mathbb R^{3n}:e^{\eta\cdot x}\Psi\in L^2\},\qquad
 D=\operatorname{dist}(0,\partial\mathcal K),\qquad d(c)=\operatorname{dist}(c,\partial\mathcal K)\quad(c\in\operatorname{int}\mathcal K).
```
By Hölder's inequality $`\mathcal K`$ is convex. It is invariant under permutations of the blocks, and zero is an interior point.

**(a)** Let the closed ball $`\overline B(c,\tau)`$ lie in $`\operatorname{int}\mathcal K`$. Then finitely many $`\eta_k\in\mathcal K`$ have a convex hull that contains this ball, so $`e^{c\cdot x+\tau|x|}\le\sum_ke^{\eta_k\cdot x}`$ and $`e^{c\cdot x+\tau|x|}\Psi\in L^2`$. Conversely this gives $`\overline B(c,\tau)\subset\mathcal K`$.

**(b)** Let $`c+\tau\nu\in\operatorname{int}\mathcal K`$ for a unit vector $`\nu`$. Then some $`\eta\in\operatorname{int}\mathcal K`$ and $`\delta>0`$ satisfy $`\eta\cdot x\ge c\cdot x+(\tau+\delta)|x|`$ on a cone around $`\nu`$: take $`\eta=c+(\tau+2\delta)\nu`$.

By (a) the full rate of $`\Psi`$ is $`D`$. A *contact* is a point of $`\partial\mathcal K`$ with length $`D`$. If $`D<\infty`$, contacts exist.

## 1. Three facts about weights

Here $`F`$ is smooth, its derivatives of the orders one to four are bounded, and $`e^F\Psi\in L^2`$. Put $`u=e^F\Psi`$, $`g=\nabla F`$ and $`\mathcal Au=g\cdot\nabla u+\frac12\Delta F\,u`$.

**Energy.** By Hardy's inequality $`W\Psi\in L^2`$, so $`\Psi\in H^2`$. Testing the equation with $`e^{2F}\overline\Psi`$ and cutoffs gives
```math
 \tfrac12\int|\nabla u|^2+\int(W-E-\tfrac12|g|^2)|u|^2=0 .                                        \tag{1}
```
The attraction is form bounded with bound zero. So $`\int|\nabla u|^2\le C\int|u|^2`$, where $`C`$ depends on $`F`$ only through $`\sup|g|`$.

**Identity.** The weighted identity for $`\chi(x/k)\Psi`$, with a cutoff $`\chi`$, and $`k\to\infty`$ gives
```math
 2\|\mathcal Au\|^2+\int F''[\nabla u,\nabla\bar u]+\int\big(F''[g,g]-\tfrac14\Delta^2F\big)|u|^2=\int g\cdot\nabla W\,|u|^2 . \tag{2}
```

**Repulsion.** Let $`T`$ exchange the electrons $`i`$ and $`j`$. The vector $`x-Tx`$ has the blocks $`\pm(x_i-x_j)`$ at $`i`$ and $`j`$ and no other. So $`g\cdot\nabla|x_i-x_j|^{-1}=-g(x)\cdot(x-Tx)\,|x_i-x_j|^{-3}`$. Average over $`x`$ and $`Tx`$. The contribution of the pair to the right side of (2) is not positive if
```math
 \big(e^{2F(x)}g(x)-e^{2F(Tx)}g(Tx)\big)\cdot(x-Tx)\ge0 .                                         \tag{3}
```
This holds in two cases.

- $`F`$ is convex. Then $`e^{2F}`$ is convex, and $`2e^{2F}g`$ is its gradient.
- $`F=c\cdot x+G(N)`$, where $`G`$ is nondecreasing and $`N`$ is convex and symmetric in the electrons. The part with $`c`$ gives $`e^{2G(N)}(e^{2c\cdot x}-e^{2c\cdot Tx})\,c\cdot(x-Tx)\ge0`$. For the other part $`\nabla N(x)\cdot(x-Tx)\ge N(x)-N(Tx)=0`$ and $`\nabla N(Tx)\cdot(x-Tx)=-\nabla N(x)\cdot(x-Tx)`$.

## 2. The rate is finite

Suppose $`\mathcal K=\mathbb R^{3n}`$. Let $`t=\sqrt{1+|x_1|^2}`$ and $`F=\lambda f`$, $`f=t-\sqrt t`$, with $`\lambda\ge1`$. This $`F`$ is convex. By (3) only the attraction of electron 1 remains on the right side of (2). There are $`c,C,R_1`$ that do not depend on $`\lambda`$ with
```math
 F''[g,g]\ge c\lambda^3t^{-3/2},\qquad |\Delta^2F|\le C\lambda t^{-2},\qquad
 |g\cdot\nabla W_{\rm nuc}|\le C\lambda t^{-2}\qquad(|x_1|\ge R_1).
```
Let $`f_1`$ be the value of $`f`$ at $`|x_1|=R_1`$. For $`|x_1|\le R_1`$ we have $`F''\ge0`$, $`|\Delta^2F|\le C\lambda`$ and $`e^F\le e^{\lambda f_1}`$, and Hardy's inequality for $`\Psi`$ itself bounds the attraction. So for large $`\lambda`$
```math
 \tfrac c2\lambda^3\int_{|x_1|\ge R_1}t^{-3/2}e^{2\lambda f}|\Psi|^2\le C'\lambda e^{2\lambda f_1} .
```
As $`f`$ increases in $`|x_1|`$, the integral of $`t^{-3/2}|\Psi|^2`$ over $`|x_1|\ge R_1`$ is $`O(\lambda^{-2})`$, hence zero. By exchange $`\Psi`$ has compact support.

Now use the weighted identity for $`\Psi`$, the weight $`F=\frac\lambda2|x|^2`$ and the molecule without nuclei. The attraction $`V`$ of the electrons by the nuclei goes to the right side: $`(H_n+V-E)\Psi=V\Psi`$. By (3)
```math
 2\|\mathcal Au\|^2+\lambda\int|\nabla u|^2\le2\operatorname{Re}\langle Vu,\mathcal Au\rangle\le2\|\mathcal Au\|^2+\tfrac12\|Vu\|^2 ,
```
and Hardy's inequality gives $`\|Vu\|^2\le C\int|\nabla u|^2`$ with $`C`$ independent of $`\lambda`$. So $`\nabla u=0`$ and $`\Psi=0`$. This contradiction shows $`D<\infty`$.

## 3. A touching ball has a radial normal

For $`c\in\operatorname{int}\mathcal K`$ let $`T(c)`$ be the set of unit vectors $`\nu`$ with $`c+d(c)\nu\in\partial\mathcal K`$. It is compact and not empty. The ball $`B(c,d(c))`$ lies in $`\mathcal K`$ and touches $`\partial\mathcal K`$ there. So the hyperplane that supports $`\mathcal K`$ at this point is orthogonal to $`\nu`$, and
```math
 \mathcal K\subset\{\eta:\eta\cdot\nu\le c\cdot\nu+d(c)\},\qquad
 d(c')\le d(c)-\nu\cdot(c'-c)\qquad(\nu\in T(c)).                                                 \tag{4}
```

> **Proposition.** Let $`0\ne c\in\operatorname{int}\mathcal K`$. Suppose that $`\nu_i\ne0`$ for all $`\nu\in T(c)`$ and all $`i`$ with $`c_i\ne0`$. Then $`T(c)`$ contains $`\hat c`$ or $`-\hat c`$.

*Proof.* Let $`\rho=d(c)`$ and suppose the contrary. For large $`|x|`$ divide the directions into a small open neighborhood $`\Gamma`$ of $`T(c)`$ and the rest. By compactness there are $`\kappa,\epsilon,\delta>0`$ such that $`|c|^2-(c\cdot\nu)^2\ge\kappa`$ on $`\Gamma`$, $`|\nu_i|\ge\epsilon`$ on $`\Gamma`$ if $`c_i\ne0`$, and by (b) finitely many $`\eta_k\in\operatorname{int}\mathcal K`$ satisfy
```math
 c\cdot x+(\rho+\delta)|x|\le\max_k\eta_k\cdot x\qquad(\hat x\notin\Gamma).                          \tag{5}
```

*The weight.* For $`R\ge1`$ and $`y\in\mathbb R^3`$ let $`\phi(y)=\sqrt{R^2+|y|^2}-R`$ and $`N(x)=\big(R^2+\sum_i\phi(x_i)^2\big)^{1/2}`$. Then $`N`$ is smooth, convex and symmetric, and $`|x|-\sqrt nR\le N\le|x|+R`$. It is $`R`$ times the same function for $`R=1`$ at $`x/R`$. So with a constant $`C`$ that depends on $`n`$ only
```math
 |\nabla N|\le1,\qquad|\partial^jN|\le CR^{2-j}/N\quad(j=2,3,4).
```
For $`\mu\ge1`$, $`0<\gamma\le\delta`$ and $`\rho/2\le\tau<\rho`$ let
```math
 F=c\cdot x+G(N),\qquad G(s)=\tau s+\gamma\,\frac{\mu s}{\mu+s}.
```
Then $`\tau\le G'\le\rho+\gamma`$, $`-\gamma/s\le G''\le0`$ and $`|G^{(j)}|\le C\gamma s^{1-j}`$ for $`j\ge2`$. The second term of $`G`$ is at most $`\gamma\mu`$, so $`e^F\Psi\in L^2`$ by (a). It increases to $`\gamma s`$ as $`\mu\to\infty`$. In the following, constants $`C`$ do not depend on $`\mu,\tau,\gamma,R`$, constants $`C_R`$ do not depend on $`\mu,\tau`$, and $`I=\int|u|^2/N`$. This integral is finite.

*The terms of (2).*

1. $`F''=G'\nabla^2N+G''\nabla N\otimes\nabla N`$ and $`\nabla^2N\ge0`$. By (1) for the weight $`F-\frac12\log N`$, $`\int|\nabla u|^2/N\le CI`$. So $`\int F''[\nabla u,\nabla\bar u]\ge-C\gamma I`$.
2. $`F''[g,g]\ge\tau\nabla^2N[g,g]-C\gamma/N`$ with $`g=c+G'\nabla N`$. As $`\frac12\phi(y)^2=\frac12|y|^2-R\sqrt{R^2+|y|^2}+R^2`$ and the root is convex, $`N\nabla^2N\le1-\nabla N\otimes\nabla N`$. So $`N\nabla^2N[\nabla N,\nabla N]\le1-|\nabla N|^2`$. With $`|\nabla\phi(y)|^2=1-R^2/(R^2+|y|^2)`$ $`N^2(1-|\nabla N|^2)=R^2+R^2\sum_i\Big(1-\frac R{\sqrt{R^2+|x_i|^2}}\Big)^2\le(1+n)R^2`$. So this term is at most $`C_R/N^2`$. On $`\Gamma`$ the blocks with $`c_i\ne0`$ are at least $`\epsilon|x|`$, so $`N\nabla^2N[c,c]\to|c|^2-(c\cdot\hat x)^2\ge\kappa`$ uniformly as $`|x|\to\infty`$. Hence $`F''[g,g]\ge(\frac{\tau\kappa}4-C\gamma)/N`$ on $`\Gamma`$ for $`N\ge C_R`$, and $`F''[g,g]\ge-(C\gamma+C_R/N)/N`$ everywhere.
3. $`|\Delta^2F|\le C/(R^2N)+C_R/N^2`$.
4. The repulsion has the good sign by (3).
5. *Attraction, $`c_i=0`$.* The block of $`g`$ is $`G'\phi(x_i)\nabla\phi(x_i)/N`$. We have $`\phi(y)\le|y|^2/(2R)`$ and $`|\nabla\phi(y)|\le\min(1,|y|/R)`$. Off a fixed ball that contains the nuclei the force is at most $`C/(RN)`$. In this ball it is at most $`CR^{-2}N^{-1}\sum_a|x_i-R_a|^{-2}`$, and Hardy's inequality for $`N^{-1/2}u`$ with item 1 bounds its integral by $`CI/R^2`$.
6. *Attraction, $`c_i\ne0`$.* Where $`|x_i|\ge\epsilon|x|`$, the force is at most $`C_R/N^2`$ for large $`|x|`$. For bounded $`|x|`$ use Hardy's inequality for $`\Psi`$. Elsewhere $`\hat x\notin\Gamma`$, and by (5) $`e^{2F}\le C_R\sum_ke^{2\eta_k\cdot x}`$. By (1) and Hardy's inequality $`\int|x_i-R_a|^{-2}e^{2\eta_k\cdot x}|\Psi|^2<\infty`$. So this part is at most $`C_R`$.

By (5) also $`\int_{\hat x\notin\Gamma}|u|^2\le C_R`$, and $`\int_{N\le s}|u|^2\le C(s)`$. Together
```math
 \tfrac{\rho\kappa}8I\le C(\gamma+1/R)I+C_R\int|u|^2/N^2+C_R .
```
Choose $`R`$ large and $`\gamma`$ small, and then split the last integral at a large value of $`N`$. So $`I\le C_R`$ for all $`\mu\ge1`$ and $`\tau<\rho`$. Let $`\mu\to\infty`$ and $`\tau\to\rho`$. By monotone convergence $`\int N^{-1}e^{2c\cdot x+2(\rho+\gamma)N}|\Psi|^2<\infty`$. So $`e^{c\cdot x+(\rho+\gamma/2)|x|}\Psi\in L^2`$, and by (a) the ball about $`c`$ with the radius $`\rho+\gamma/2`$ lies in $`\mathcal K`$. This contradicts $`\rho=d(c)`$. $`\square`$

## 4. Contacts fill an open set

**The lemma on constants.** Let $`\hat c\in T(c)`$ for all $`c\ne0`$ on a segment that avoids zero. Then $`h(c)=|c|+d(c)`$ is constant on the segment. Indeed (4) gives $`h(c')-h(c)\le|c'|-|c|-\hat c\cdot(c'-c)\le C|c'-c|^2`$. Exchange $`c`$ and $`c'`$. So $`h`$ has derivative zero.

**Normals near a contact.** Let $`\zeta=D\omega`$ be a contact, $`c\in\operatorname{int}\mathcal K`$ and $`\nu\in T(c)`$. The ball $`B(0,D)`$ lies in $`\overline{\mathcal K}`$, so (4) gives $`D\le c\cdot\nu+d(c)`$. With $`d(c)\le|\zeta-c|`$ this is
```math
 \omega\cdot\nu\ge1-2|\zeta-c|/D .                                                                  \tag{6}
```

**Contacts with the same blocks.** Let $`J`$ be the set of $`i`$ with $`\omega_i\ne0`$. For $`0<t<1`$ put $`c_0=t\zeta`$. Then $`d(c_0)=(1-t)D`$, since $`B(0,D)\subset\overline{\mathcal K}`$ and $`\zeta\in\partial\mathcal K`$. Choose $`t`$ close to one, and let $`c`$ be close to $`c_0`$ with $`c_i\ne0`$ for exactly the $`i\in J`$. By (6) every $`\nu\in T(c)`$ is so close to $`\omega`$ that $`\nu_i\ne0`$ for $`i\in J`$, and that $`-\hat c\notin T(c)`$. By the proposition $`\hat c\in T(c)`$. So $`h(c)=h(c_0)=D`$, and $`c+d(c)\hat c=D\hat c`$ is a contact. Hence all $`D\omega'`$ with $`\omega'`$ near $`\omega`$ and with zero blocks outside $`J`$ are contacts.

**The rate of one electron.** The contacts form a compact set. Take a contact $`D\omega`$ with the largest $`|\omega_j|`$ for some $`j`$ with $`\omega_j\ne0`$. Suppose that another block of $`\omega`$ is not zero. Lengthen the block $`j`$ a little and normalize. This gives a unit vector near $`\omega`$ with the same nonzero blocks and a longer block $`j`$. It gives a contact, a contradiction. So $`\omega`$ has the single block $`j`$. By exchange every electron has such a contact $`De`$. For $`t>D`$ this excludes $`e^{t|x_j|}\Psi\in L^2`$, because $`te\notin\mathcal K`$.

## 5. The other electrons stay

Let now $`\zeta=D\omega`$ be a contact with the largest number $`m`$ of nonzero blocks. After a permutation they are the first $`m`$ blocks. By section 4 all unit vectors near $`\omega`$ with the same nonzero blocks give contacts. So we can change $`\omega`$ a little and assume that its first $`m`$ blocks are distinct. Let $`\mathcal V`$ be an open set of unit vectors of $`\mathbb R^{3m}`$ around $`\omega`$ such that all $`D\omega'`$, $`\omega'\in\mathcal V`$, are contacts with nonzero distinct blocks, and let $`K\subset\mathcal V`$ be compact. If $`m=n`$, there are no other electrons.

**Claim.** There is $`s_*>0`$ such that $`(D\omega',se)\in\overline{\mathcal K}`$ for $`\omega'\in K`$, $`0\le s\le s_*`$ and all unit vectors $`e`$ in which only one of the other electrons moves.

*Proof.* Let $`e`$ belong to electron $`j`$. Choose $`t<1`$ close to one and then $`s_0>0`$ small, with $`s_0<\sqrt{1-t^2}\,D`$. For $`0\le s\le s_0`$ put $`c(s)=(tD\omega',se)`$. Its length is less than $`D`$, so it lies in $`\operatorname{int}\mathcal K`$. By (6) every $`\nu\in T(c(s))`$ is close to $`(\omega',0)`$, uniformly on $`K`$. So its first $`m`$ blocks are not zero, and $`-\hat c(s)\notin T(c(s))`$.

By (4) for $`c(0)`$, where $`(\omega',0)`$ is a normal orthogonal to $`e`$, the function $`d(c(s))`$ is largest at $`s=0`$, with the value $`(1-t)D`$. It is concave. So it has this value exactly on an interval $`[0,s_1]`$. If $`0<s\le s_0`$ and some $`\nu\in T(c(s))`$ has $`\nu_j=0`$, then $`\nu\cdot e=0`$. By (4) $`d(c(s))`$ is the largest value, and $`s\le s_1`$. For $`s_1<s\le s_0`$ the proposition therefore gives $`\hat c(s)\in T(c(s))`$. By the lemma on constants
```math
 h(c(s_0))=h(c(s_1))=\sqrt{t^2D^2+s_1^2}+(1-t)D .
```
On the other hand $`h(c(s_0))>D`$. This is clear if $`s_1=s_0`$. Otherwise $`h(c(s_0))\,\hat c(s_0)\in\partial\mathcal K`$. Its length is at least $`D`$, and it is not $`D`$, since there is no contact with $`m+1`$ nonzero blocks. As $`h`$ is continuous, it is at least $`D+\kappa_0`$ for all $`\omega'\in K`$ and all $`e`$, with one $`\kappa_0>0`$. And $`h(c(s_1))\le D+s_1`$. So $`s_1\ge s_*=\min(\kappa_0,s_0)`$. For $`s\le s_*`$ the ball about $`c(s)`$ with radius $`(1-t)D`$ lies in $`\overline{\mathcal K}`$. It contains $`(D\omega',se)`$ in its closure. $`\square`$

**Escape data.** Let $`y`$ be the positions of the other $`q=n-m`$ electrons, and $`r=|X|`$ the length of the first $`m`$ blocks. For $`q\ge1`$ put $`b=s_*/(2n)`$. For $`q=0`$ take any $`b>0`$.

- *The weight.* If $`q=0`$, then $`r=|x|`$ and $`|y|=0`$, and $`e^{aDr}\Psi\in L^2`$ for $`a<1`$ by (a). Let now $`q\ge1`$, $`\hat X\in K`$, and let $`y_j`$ be the longest block of $`y`$. Then $`(D\hat X,s_*\hat y_j)\cdot x\ge Dr+2b|y|`$. By the claim the points $`(D\omega',s_*e)`$ with $`\omega'\in K`$ form a compact subset of $`\overline{\mathcal K}`$, and zero is an interior point of $`\mathcal K`$. So for $`\frac12<a<1`$ the points $`a(D\omega',s_*e)`$ form a compact subset of $`\operatorname{int}\mathcal K`$. As in (a) there are finitely many $`\eta_k\in\mathcal K`$, fixed for $`a`$, with $`e^{aDr+b|y|}\le\sum_ke^{\eta_k\cdot x}`$ over $`K`$. So $`e^{aDr+b|y|}\Psi\in L^2`$ over $`K`$.
- *No better rate.* Suppose that $`e^{(D+\epsilon)r}\Psi\in L^2`$ over an open part of $`\mathcal V`$ and $`|y|<\epsilon'r`$. Let $`\omega'`$ be in this part. For small $`\tau,\theta>0`$ the function $`e^{D\omega'\cdot X+\tau|x|}`$ is at most $`e^{(D+\epsilon)r}`$ there, and elsewhere at most $`e^{(1-\theta)D|x|}`$. By (a) a ball about $`D\omega'`$ lies in $`\mathcal K`$, and $`D\omega'`$ is no contact. This is a contradiction.

With section 4 these are all three properties of escape data.

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| The weighted identity | `Proofs/WeightedIdentity` |
| §1 | `Analysis/WeightedEnergy`, `WeightedInequality`, `Exchange` |
| §2 | `Analysis/OneElectronWeight`, `Proofs/FiniteRate` |
| §3 | `Analysis/SoftNorm`, `SoftForm`, `ConeWeight`, `ConeEstimate`, `Proofs/ConeIntegral`, `TouchingBall` |
| (a), (b) | `Proofs/Exponents`, `EigenvectorDomain` |
| (4), the lemma on constants, (6) | `Proofs/ExponentDomain` |
| §4 | `Proofs/Contacts` |
| §5 | `Proofs/Staying`, `EscapeExists` |

The definitions are `IsLocalizedEigenvector` and `IsEscape` in `Eigenvectors.lean`. The statements are `WeightedIdentity` and `EscapeExists` in `Statements/Removal.lean`.
