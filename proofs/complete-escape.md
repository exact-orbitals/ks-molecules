# The electrons never leave all together

From a localized eigenvector of at least two electrons never all electrons leave in one cone of directions. So in every step of the [proof of positivity](positivity.md) at least one electron stays. The notation is that of the [overview](README.md#notation).

> **Theorem.** A localized eigenvector of $`n\ge2`$ electrons has no [escape data](escape.md#statement) with $`m=n`$.

**The idea.** Suppose that all electrons leave. Then the wave function has a leading term $`e^{-D|X|}|X|^{-\gamma(X)}A(X)`$. Let one electron be at $`y`$ and the others at $`\kappa x`$ with a large factor $`\kappa`$. The slow electron feels the nuclei most, and the leading term grows like the power $`S^{\alpha\kappa|x|/|y|}`$ of the common distance $`S`$, with $`\alpha=Z/D`$. The wave function continues to complex $`\kappa`$ in the right half-plane. There one weighted estimate shows that it is smaller than the continued leading term by a factor $`e^{-\alpha|\kappa|}`$ in all directions of $`\kappa`$. A holomorphic function on a half-plane with this decay is zero. So $`A=0`$, and this is impossible.

## Setting

Let $`\Psi`$ be a localized eigenvector of $`H_n`$, $`n\ge2`$, with escape data for which all electrons leave. $`E`$ is its energy, $`D`$ the rate, $`Z=\sum_aZ_a`$ and $`\alpha=Z/D`$. By the [ion lemma](ion-at-infinity.md#statement) for $`q=0`$
```math
 E=-\tfrac12D^2 .
```
$`y`$ is the position of one electron and $`x`$ are the positions of the others. Put $`X=(x,y)`$, $`r=|x|`$ and $`s=|y|`$.

For a complex number $`\kappa`$ with $`\operatorname{Re}\kappa>0`$ write $`q=|\kappa|`$, $`e=\kappa/q`$, $`\beta=\arg\kappa`$ and $`\vartheta=\operatorname{Re}e=\cos\beta`$. Let
```math
 \mathcal R(\kappa)=\mathcal R(\kappa;X)=(\kappa^2r^2+s^2)^{1/2},\qquad\operatorname{Re}\mathcal R>0 .
```
As $`|\mathcal R+\kappa r|\ge qr`$ and $`(\mathcal R-\kappa r)(\mathcal R+\kappa r)=s^2`$,
```math
 |\mathcal R-\kappa r|\le\frac{s^2}{qr},\qquad
 0\le\operatorname{Re}\mathcal R-\vartheta qr\le\frac{4\vartheta s^2}{qr}\quad\text{for }2s^2\le q^2r^2 .        \tag{1}
```

## 1. All directions

**Every direction is a direction of escape.** Let $`\mathcal K`$ be the convex set of the page on [escape](escape.md#setting). If $`\omega`$ is a direction of the escape data, then $`D\omega`$ is a contact. Otherwise $`D\omega\in\operatorname{int}\mathcal K`$, and by (b) of that page $`e^{(D+\delta)|X|}\Psi\in L^2`$ over a cone about $`\omega`$ for some $`\delta>0`$. This contradicts *no better rate*. Let $`\Omega`$ be the set of unit vectors of $`\mathbb R^{3n}`$ in which every block is nonzero. It is connected, because its complement has codimension three. The contacts in $`D\Omega`$ are a closed part of $`D\Omega`$. They are also open in $`D\Omega`$, by [contacts with the same blocks](escape.md#4-contacts-fill-an-open-set). So all points of $`D\Omega`$ are contacts. The [last argument of that page](escape.md#5-the-other-electrons-stay) then gives the escape data for the set $`\mathcal V`$ of all unit vectors with nonzero distinct blocks.

**The leading term.** The theorem on the [expansion](expansion.md#statement) holds for $`q=0`$, $`L=0`$ and the cone $`\mathcal C`$ of all $`X`$ with nonzero distinct blocks. Let
```math
 \gamma(X)=\frac{3n-1}2+\frac{|X|}D\Big(-\sum_i\frac Z{|X_i|}+\sum_{i<k}\frac1{|X_i-X_k|}\Big).
```
By the additions 2 and 5 of the theorem, with $`J=1`$ and the grade zero, there is for each spin a smooth function $`A`$ on $`\mathcal C`$, homogeneous of degree zero, with
```math
 \lim_{S\to\infty}\int a(X)\,e^{DS|X|}(S|X|)^{\gamma(X)}\,\Psi(SX)\,dX=\int a\,A\,dX\qquad(a\in C_c^\infty(\mathcal C)).   \tag{2}
```
On no nonempty open cone in $`\mathcal C`$ are all these functions zero. Otherwise all expansions vanish there: if the first coefficient is zero, the equation of each later order has only the polynomial solution zero. Then $`\Psi`$ has a better rate, and this contradicts the escape data.

## 2. The continuation

For real $`t`$ and constants $`c_0>0`$, $`C_0\ge1`$ let $`G_t`$ be the set of all $`X`$ with
```math
 s>C_0,\qquad r>C_0s,\qquad r>C_0(1+|t|)^{C_0},\qquad|x_i|>c_0r,\qquad|x_i-x_k|>c_0r .
```

> **Theorem A.** For every $`c_0>0`$ there are $`C_0`$ and, for each spin, functions $`u_t`$ on $`G_t`$, $`t\in\mathbb R`$, with $`u_0=\Psi`$ and the following properties. Write $`\Psi(\kappa x,y)=u_t(\operatorname{Re}\kappa\,x,y)`$ with $`t=-\operatorname{Im}\kappa/\operatorname{Re}\kappa`$.
>
> 1. *Bounds.* For all $`t`$ and $`\varrho\ge1`$
> ```math
>  \int_{G_t,\ \varrho\le r\le2\varrho}e^{2Dr}|u_t|^2\le e^{2C_0\varrho^{1/3}+2C_0(1+|t|)^{C_0}},\qquad
>  \int_{\varrho\le|X|\le2\varrho}e^{2D|X|}|\Psi|^2\le e^{2C_0\varrho^{1/3}} .
> ```
> 2. *Equation.* In $`G_t`$
> ```math
>  -\tfrac12(1-it)^{-2}\Delta_xu_t-\tfrac12\Delta_yu_t+W_tu_t=-\tfrac12D^2u_t,\qquad\Big|W_t+\frac Zs\Big|\le C_0\Big(\frac1r+\frac1{s^2}\Big).
> ```
> 3. *Holomorphy.* The integral of $`\Psi(\kappa x,y)`$ against a fixed function in $`L^2`$ with compact support is holomorphic in $`\kappa`$, as long as the support stays in the region.

The second bound is the theorem on [shells](shell-bound.md). The rest is proved on the page on the [continuation](continuation.md). Properties 1 and 2 are meant for functions in $`L^2`$ with a weak gradient in $`L^2`$ on compact sets.

**The patch.** Fix $`X_0=(x_0,y_0)`$ with $`|x_0|=|y_0|=1`$, where the blocks of $`x_0`$ are nonzero and distinct. For small $`\rho>0`$ let
```math
 \mathcal P_\rho=\{\tau X:\ 1\le\tau\le\tfrac32,\ |x|=1,\ |X-X_0|\le\rho\} .
```
Fix $`\rho`$ such that this is a set of separated positions also for $`3\rho`$, and take Theorem A for a corresponding $`c_0`$. On $`\mathcal P_{3\rho}`$ the numbers $`r`$ and $`s`$ are between $`\frac45`$ and $`\frac85`$, and $`r/s\ge\frac12`$. Write $`\|\cdot\|_\rho`$ for the norm of $`L^2(\mathcal P_\rho)`$.

## 3. A bound in a sector

**Lemma 1.** *There is $`\nu\in(0,\frac1{50}]`$ such that for every $`\delta>0`$ there is $`q_1`$ with*
```math
 \big\|e^{DS\mathcal R(\kappa)}\,\Psi(\kappa Sx,Sy)\big\|_{3\rho}\le\exp\!\Big(\vartheta\big(6C_0(qS)^{1/3}+\delta S/q\big)\Big)
 \qquad\text{for } q\ge q_1,\ \vartheta\ge q^{-\nu},\ S\ge q^2 .
```

All terms have the factor $`\vartheta`$, and $`\delta`$ is as small as we like. Section 5 needs both close to the imaginary axis.

*Proof.* By (1) and the first bound of Theorem A the left side is at most
```math
 \exp\!\big(C_0(\vartheta qS)^{1/3}+C_0(2/\vartheta)^{C_0}+C_1\vartheta S/q\big) .                                      \tag{3}
```
For real $`\kappa`$ we have $`S\mathcal R=|(\kappa Sx,Sy)|`$, and the second bound gives $`\exp(2C_0(qS)^{1/3})`$.

Let $`\epsilon=q^{-4\nu}`$ for the given $`\kappa`$ and $`\nu=1/(50C_0)`$, and consider the sector $`\operatorname{Re}z\ge\epsilon|z|`$, $`|z|\ge q_0=4C_0/\epsilon`$. For $`b\in L^2(\mathcal P_{3\rho})`$ of norm one the function $`F(z)=\int b\,e^{DS\mathcal R(z)}\Psi(zSx,Sy)`$ is holomorphic there, by the third property in Theorem A, because the exponential is holomorphic in $`z`$ and continuous on the patch. For large $`q`$ the points $`(zSx,Sy)`$ lie in the region of the continuation there, because $`(2/\epsilon)^{C_0}\le S`$. It is enough to bound $`|F(\kappa)|`$. The bounds do not change if $`z`$ is replaced by $`\bar z`$, so let $`\operatorname{Im}\kappa\le0`$. On the boundary of the lower half of the sector $`\log|F(z)|`$ is at most

- $`A_1|z|^{1/3}`$ with $`A_1=2C_0S^{1/3}`$ on the real axis,
- $`A_2|z|^{1/3}+A_3+A_4/|z|`$ with $`A_2=C_0(\epsilon S)^{1/3}`$, $`A_3=C_0(2/\epsilon)^{C_0}`$, $`A_4=C_1\epsilon S`$ on the ray $`\operatorname{Re}z=\epsilon|z|`$,
- $`A_5=Cq_0S`$ on the arc $`|z|=q_0`$.

Compare with the real part of
```math
 2A_1e^{-i\pi/3}z^{1/3}+2A_2z^{1/3}+A_3+2A_4e^{-i\pi/4}z^{-1}+4A_5e^{-3\pi i/8}(q_0/z)^{3/2} .
```
For $`-\frac\pi2\le\arg z\le0`$ the real part of each term is not negative, and the sum is at least $`\log|F|`$ on the boundary: the cosines are at least $`\frac12`$ for the first term on the real axis, and at least $`\frac12`$, $`\frac12`$ and $`\frac14`$ for the second, fourth and fifth term everywhere. A small multiple of $`e^{3\pi i/8}z^{3/2}`$ takes care of large $`|z|`$. So the maximum principle gives the bound inside. The first term is smaller there than on the axis:
```math
 \operatorname{Re}\big(e^{-i\pi/3}z^{1/3}\big)=|z|^{1/3}\sin\tfrac{\pi/2+\arg z}3\le|z|^{1/3}\sin(\tfrac\pi2+\arg z)=|z|^{1/3}\,\frac{\operatorname{Re}z}{|z|} .
```
At $`z=\kappa`$ this is
```math
 \log|F(\kappa)|\le2A_1\vartheta q^{1/3}+2A_2q^{1/3}+A_3+\frac{2A_4}q+4A_5\Big(\frac{q_0}q\Big)^{3/2} .
```
The first term is $`4C_0\vartheta(qS)^{1/3}`$. The second one is at most $`2C_0\vartheta(qS)^{1/3}`$, as $`\epsilon^{1/3}\le q^{-\nu}\le\vartheta`$. By $`S/q\ge q`$ and $`\vartheta\ge q^{-\nu}`$ each of the other three is at most $`C\vartheta S/q`$ times a negative power of $`q`$. $`\square`$

## 4. The weighted estimate

Now fix $`e`$ with $`|e|=1`$ and $`\vartheta>0`$, and turn the coordinates $`x`$: let $`u(x,y)=\Psi(ex,y)`$. For $`r_0>0`$ put
```math
 P=\Big(e^2+\frac{s^2}{r^2}\Big)^{1/2},\qquad \mathcal R=\mathcal R(e)=rP,\qquad f=\frac rs\log\frac r{r_0},\qquad
 \varphi=D\mathcal R-\alpha ef,\qquad v=e^\varphi u .
```
The second part of $`\varphi`$ removes the attraction $`-Z/s`$, which is the largest term.

**Lemma 2.** *There is a constant $`C_2`$ with the following property. Let $`q\ge1`$ with $`q^2\vartheta\ge8`$. Let $`\chi\ge0`$ be a test function with support in the region of the continuation, in $`r\ge r_0`$ and $`\frac12r\le qs\le2r`$, and let $`\lambda`$ be a real smooth function. Suppose that on the support of $`\chi`$ we have*
```math
 C_2\Big(\alpha^2\vartheta|\nabla f|^2+\frac{|\nabla\lambda|^2+|\nabla P|^2}\vartheta+\frac{C_0}{\vartheta r}+\frac{C_0}{s^2}+\frac Z{q^2s}\Big)\le\frac{D}{r}X\cdot\nabla\lambda .   \tag{4}
```
*Then*
```math
 \int e^{-\lambda}|v|^2\chi^2\,\frac DrX\cdot\nabla\lambda\le C_2\int e^{-\lambda}|v|^2\Big(\frac{|\nabla\chi|^2}\vartheta+\frac Dr\chi\,|X\cdot\nabla\chi|\Big).   \tag{5}
```

*Proof.* Let $`K`$ be the diagonal matrix with the entries $`e^{-2}`$ for the coordinates $`x`$ and one for $`y`$. By Theorem A
```math
 -\tfrac12\operatorname{div}(K\nabla u)+\big(-\tfrac Zs+w+\tfrac12D^2\big)u=0,\qquad|w|\le C_0\Big(\frac1{\vartheta r}+\frac1{s^2}\Big).
```

*Three facts.* First, $`\nabla\mathcal R=(e^2x,y)/\mathcal R`$ and $`\mathcal R=rP`$, so
```math
 PK\nabla\mathcal R=\frac Xr .                                                                                       \tag{6}
```
This is a real vector field. It is the reason for the factor $`P`$ in the test function. Second, $`\mathcal R`$ and $`P`$ are homogeneous of the degrees one and zero, so $`X\cdot\nabla\mathcal R=rP`$, $`X\cdot\nabla P=0`$ and $`X\cdot\nabla f=r/s`$. Third, $`|P-e|\le s^2/r^2\le4/q^2\le\vartheta/2`$. With $`\operatorname{Re}e^3\le4\vartheta`$ and $`|\operatorname{Im}e^2|\le2\vartheta`$ this gives for both entries of $`K`$
```math
 \operatorname{Re}(PK)\ge\tfrac12\vartheta,\qquad|\operatorname{Im}(ePK)|\le C\vartheta,\qquad\operatorname{Re}(e^2PK)\le C\vartheta .   \tag{7}
```

*The test.* Multiply the equation by $`2\chi^2Pe^{\varphi+\bar\varphi-\lambda}\bar u=2e^{\varphi-\lambda}\chi^2P\bar v`$ and integrate. As $`e^\varphi\nabla u=\nabla v-v\nabla\varphi`$, the real part of the integral of $`e^{-\lambda}`$ times
```math
 K(\nabla v-v\nabla\varphi)\cdot\Big[\big(\nabla(\chi^2P)-\chi^2P\nabla\lambda+\chi^2P\nabla\varphi\big)\bar v+\chi^2P\nabla\bar v\Big]
 +\chi^2P\Big(-\frac{2Z}s+2w+D^2\Big)|v|^2
```
is zero. By (6) $`PK\nabla\varphi=\frac DrX-\alpha ePK\nabla f`$. The terms are as follows.

- *Two derivatives of $`v`$.* $`\chi^2\operatorname{Re}(PK)\nabla v\cdot\nabla\bar v\ge\frac12\vartheta\chi^2|\nabla v|^2`$.
- *The transport terms* $`\chi^2PK\nabla\varphi\cdot(\bar v\nabla v-v\nabla\bar v)`$. The bracket is imaginary and the field $`\frac DrX`$ is real, so this part drops out. By (7) the other part is at most $`C\alpha\vartheta\chi^2|\nabla f||v||\nabla v|`$.
- *One derivative of $`v`$ and one of $`\chi^2P`$ or $`\lambda`$.* At most $`C(\chi|\nabla\chi|+\chi^2|\nabla P|+\chi^2|\nabla\lambda|)|v||\nabla v|`$.
- *The gain.* $`-(\nabla(\chi^2P)-\chi^2P\nabla\lambda)\cdot K\nabla\varphi\,|v|^2`$ contains $`\frac Dr\chi^2X\cdot\nabla\lambda\,|v|^2`$ and $`-\frac{2D}r\chi X\cdot\nabla\chi\,|v|^2`$. The term with $`X\cdot\nabla P`$ is zero. The rest is at most $`C\alpha|\nabla f|(\chi|\nabla\chi|+\chi^2|\nabla P|+\chi^2|\nabla\lambda|)|v|^2`$.
- *No derivative of $`v`$, $`\chi`$ and $`\lambda`$.* By (6) and the second fact
```math
 PK\nabla\varphi\cdot\nabla\varphi=D^2P-\frac{2\alpha De}s+\alpha^2e^2PK\nabla f\cdot\nabla f .
```
As $`\alpha D=Z`$, the sum with the last term of the test is $`\chi^2|v|^2`$ times $`\frac{2Z}s(e-P)+2Pw-\alpha^2e^2PK\nabla f\cdot\nabla f`$. By (7) its real part is at least $`-C\big(\frac Z{q^2s}+|w|+\alpha^2\vartheta|\nabla f|^2\big)`$.

The first item absorbs all products with $`|\nabla v|`$. The products $`\alpha|\nabla f||\nabla\lambda|`$, $`\alpha|\nabla f||\nabla P|`$ and $`\alpha|\nabla f||\nabla\chi|`$ are at most $`\alpha^2\vartheta|\nabla f|^2`$ plus the squares of the other factors over $`\vartheta`$. By (4) half of the gain absorbs the errors with $`\chi^2`$. $`\square`$

## 5. The estimate out to infinity

**Proposition 3.** *There are $`\nu\in(0,\frac1{50}]`$, $`A,N`$ and $`K_0\ge2`$ such that for every $`K\ge K_0`$ there are $`B`$ and $`q_2`$ with*
```math
 \Big\|\exp\!\Big(DS\mathcal R(\kappa)-\alpha\kappa\frac rs\log\frac{rS}{Kq^2}\Big)\Psi(\kappa Sx,Sy)\Big\|_\rho\le S^N\exp\!\Big(\big(B+\tfrac AK\log S\big)\operatorname{Re}\kappa\Big)
```
*for $`q\ge q_2`$, $`\vartheta\ge q^{-\nu}`$ and $`S\ge2Kq^2`$.*

*Proof.* Take $`r_0=Kq^3`$ in section 4. At the point $`(qSx,Sy)`$ the function $`v`$ is the function on the left side. In the following $`C`$ does not depend on $`K,q,\vartheta,S`$.

*The cutoff.* The direction of $`X`$ is measured by $`\omega=(x,qy)/r`$. Let $`\eta`$ and $`b`$ be smooth functions of $`\omega`$ with values in $`[0,1]`$: $`\eta=0`$ for $`|\omega-X_0|\le\rho`$ and $`\eta=1`$ for $`|\omega-X_0|\ge2\rho`$, and $`b=1`$ for $`|\omega-X_0|\le2\rho`$ and $`b=0`$ for $`|\omega-X_0|\ge3\rho`$. Let $`g(r)`$ be zero for $`r\le r_0`$ and for $`r\ge2R_1`$, one for $`2r_0\le r\le R_1`$, with $`|g'|\le C/r`$. Put $`\chi=b\,g`$. On its support $`qs/r`$ is close to one, and for large $`q`$ the point $`(ex,y)`$ is in the region of the continuation. Derivatives of functions of $`\omega`$ are at most $`Cq/r`$, and $`X\cdot\nabla`$ of them is zero.

*The weight.* With $`k=m\vartheta q`$, $`m=A/K`$, $`\kappa_1=a\vartheta/q^2`$ and a number $`T>0`$ let
```math
 \lambda=k\log\frac r{r_0}+2\kappa_1\big(r\eta^2+\sqrt{T^2+r^2}-T\big),\qquad
 \frac1rX\cdot\nabla\lambda=\frac kr+2\kappa_1\Big(\eta^2+\frac r{\sqrt{T^2+r^2}}\Big).
```

*Condition (4).* Choose $`A`$ large, then $`a`$ small, then $`K_0`$ large, and for given $`K`$ the number $`q_2`$ large. As $`\vartheta\ge q^{-\nu}`$, the product $`\vartheta^2q`$ is as large as we like.

- With $`\ell=\log(r/r_0)`$ we have $`|\nabla f|^2\le C(1+\ell)^2q^4/r^2`$ and $`(1+\ell)^2\le4r/r_0`$. So $`\alpha^2\vartheta|\nabla f|^2\le C\alpha^2\vartheta q/(Kr)`$. This is a small part of $`Dk/r=DA\vartheta q/(Kr)`$ for large $`A`$.
- $`|\nabla\lambda|^2/\vartheta`$ is at most $`Ck^2/(\vartheta r^2)`$ plus $`C\kappa_1^2q^2(\eta^2+r/\sqrt{T^2+r^2})/\vartheta`$. The first part is $`Cmq/r\le Cm/K`$ times $`k/r`$, and the second one is $`Ca`$ times a part of the gain.
- $`|\nabla P|^2/\vartheta\le C/(q^2r^2\vartheta)`$, $`1/(\vartheta r)`$, $`1/s^2\le Cq^2/r^2\le C/(qr)`$ and $`Z/(q^2s)\le CZ/(qr)`$ are small parts of $`k/r`$ for large $`q`$.

*The right side of (5).* There $`|\nabla\chi|^2/\vartheta+\chi|X\cdot\nabla\chi|/r\le Cq^2/\vartheta\le Cq^3`$. Divide the support into the shells $`\zeta\le r\le\frac32\zeta`$ with $`\zeta=(\frac32)^ir_0`$, and put $`S'=\zeta/q\ge q^2`$. On a shell $`X=(qS'x',S'y')`$ with $`(x',y')\in\mathcal P_{3\rho}`$. As $`|e^{-\alpha ef}|\le1`$, Lemma 1 with $`\delta=a/2`$ gives
```math
 \int_{\rm shell}|v|^2\le\zeta^{3n}\exp\!\Big(\vartheta\big(12C_0(qS')^{1/3}+aS'/q\big)\Big).
```
Where $`b`$ varies, $`\eta=1`$, so $`e^{-\lambda}\le e^{-2\kappa_1r}\le e^{-2a\vartheta S'/q}`$. This outweighs the last factor, since $`12C_0(qS')^{1/3}\le\frac12aS'/q+Cq`$. The sum over the shells is at most $`Cq^{N'}e^{C\vartheta q}`$. Where $`g`$ varies near $`r_0`$, we have $`S'\le CKq^2`$, and the integral is at most $`q^{N'}e^{C_K\vartheta q}`$. Where $`g`$ varies near $`R_1`$, the weight contains $`e^{-2\kappa_1(r-T)}`$, and the integral tends to zero for $`R_1\to\infty`$. So the right side is at most $`C_Kq^{N'}e^{C_K\vartheta q}`$, for every $`T`$.

*The left side.* Let $`X=(qSx,Sy)`$ with $`(x,y)\in\mathcal P_\rho`$. Then $`\eta=0`$, $`\chi=1`$ and $`qS\le r\le\frac32qS`$. Take $`T=1+3\kappa_1(qS)^2`$. As $`\sqrt{T^2+r^2}-T\le r^2/2T`$, this gives $`\lambda\le k\log S+1`$. The gain is at least $`Dk/r\ge cm\vartheta/S`$. So the square of the left side of the proposition is at most $`C_KS\,q^{N'+1}e^{(C_K+m\log S)\vartheta q}`$, and $`q\le S`$. $`\square`$

## 6. The half-plane

**Lemma 4.** *Let $`0\le b<1`$, $`c>0`$ and $`W>0`$. There are $`t_0`$ and a function $`G(t)`$ with the following property. Let $`F`$ be holomorphic for $`W<|\kappa|<\Lambda`$, $`|\kappa|^b<\operatorname{Re}\kappa`$, with $`|F(\kappa)|\le M_0\exp(-c|\kappa|+M\operatorname{Re}\kappa)`$. Then for real $`t\ge t_0`$ and $`\Lambda\ge G(t)`$ we have*
```math
 |F(t)|\le M_0\exp\!\Big(Mt-\frac c{4\pi}\,t\log\Lambda+G(t)\Big).
```

*Proof.* Replace $`F`$ by $`Fe^{-M\kappa}`$, so $`M=0`$. Let $`b<a<1`$. For large $`|z|`$ the map $`z\mapsto z+z^a`$ takes the half-plane $`\operatorname{Re}z\ge0`$ into the region $`|\kappa|^b<\operatorname{Re}\kappa`$, because $`\operatorname{Re}z^a\ge\cos(\frac{a\pi}2)|z|^a`$, and it changes $`|z|`$ by a factor between $`\frac12`$ and $`2`$. After this change of variables and a change of the unit, $`F`$ is holomorphic near the closed half-disc $`\operatorname{Re}z\ge0`$, $`1\le|z|\le\Lambda'`$, with $`|F|\le M_0e^{-c'|z|}`$, where $`\Lambda/\Lambda'`$ is fixed and $`c'`$ is $`c/2`$ times the unit. Let $`N=\frac{2c'}\pi\log\Lambda'`$. By $`|\arg z|\le\frac\pi2`$
```math
 \Big|\exp\!\Big(Nz-\frac{2c'}\pi z\log z\Big)\Big|\le\exp\!\Big(\operatorname{Re}z\,\Big(N-\frac{2c'}\pi\log|z|\Big)+c'|z|\Big).
```
So the product of $`F`$ with this function is at most $`M_0`$ for $`\operatorname{Re}z=0`$ and for $`|z|=\Lambda'`$, and at most $`M_0e^N`$ for $`|z|=1`$. By the maximum principle $`|F(t)|\le M_0\exp(-N(t-1)+\frac{2c'}\pi t\log t)`$ for real $`t`$. Go back to the old variable. $`\square`$

The region in Lemma 4 has to be nearly the whole half-plane. On a sector with a smaller angle the function $`e^{-\kappa\log^2\kappa}`$ has the decay $`e^{-c|\kappa|}`$ in all directions, and it is not zero.

**A holomorphic weight.** Let
```math
 h_S(\kappa)=h_S(\kappa;X)=\exp\!\Big(DS\mathcal R(\kappa)-\alpha\kappa\frac rs\big(\log S-2\log\kappa\big)\Big).
```
It is holomorphic in $`\kappa`$. As $`2\log\kappa=2\log q+2i\beta`$, it is the weight of Proposition 3 times
```math
 \exp\!\Big(\alpha\kappa\frac rs\Big(\log\frac rK+2i\beta\Big)\Big),\qquad\text{of size}\quad\exp\!\Big(\alpha\frac rs\Big(\operatorname{Re}\kappa\log\frac rK-2q\beta\sin\beta\Big)\Big).
```
Here $`r\le K`$, $`r/s\ge\frac12`$ and $`\beta\sin\beta\ge1-\cos\beta`$, so the size is at most $`e^{-\alpha q+\alpha\operatorname{Re}\kappa}`$. With Proposition 3 this gives
```math
 \|h_S(\kappa)\Psi(\kappa Sx,Sy)\|_\rho\le S^N\exp\!\Big(-\alpha|\kappa|+\big(B+\alpha+\tfrac AK\log S\big)\operatorname{Re}\kappa\Big)
```
for $`q_2\le|\kappa|\le(S/2K)^{1/2}`$ and $`\operatorname{Re}\kappa\ge|\kappa|^{1-\nu}`$. Apply Lemma 4 to the integrals of this function against functions of norm one, with $`c=\alpha`$, $`\Lambda=(S/2K)^{1/2}`$ and $`K\ge16\pi A/\alpha`$. For real $`t\ge t_0`$ and large $`S`$ we get
```math
 \|h_S(t)\Psi(tSx,Sy)\|_\rho\le C(t)\,S^{N-\alpha t/16\pi} .                                                              \tag{8}
```

## 7. The contradiction

For real $`t`$ and $`X\in\mathcal P_\rho`$ let $`Y=(tx,y)`$. Then
```math
 |h_S(t)|=e^{DS|Y|}S^{-\alpha tr/s}\,t^{2\alpha tr/s},\qquad\gamma(Y)\le C-\alpha t\frac rs\quad(t\ge C).
```
For the second formula drop all $`-Z/|Y_i|`$ but the one of the electron at $`y`$, and use $`|Y|\ge tr`$. The repulsion contributes at most $`C`$, because all distances between the electrons are at least $`ct`$ and $`|Y|\le Ct`$. The constant does not depend on $`t`$. So
```math
 e^{DS|Y|}(S|Y|)^{\gamma(Y)}\le C(t)\,S^C\,|h_S(t)| .
```
Let $`a`$ be a test function with support in the open set $`\mathcal W_t`$ of all inner points of $`\{(tx,y):X\in\mathcal P_\rho\}`$. By (8) the integral in (2) is at most $`C(t)S^{C+N-\alpha t/16\pi}`$. The exponent is negative for large $`t`$. Fix such a $`t`$ for all spins. Then (2) gives $`\int aA=0`$ for all these $`a`$, so $`A=0`$ on $`\mathcal W_t`$ and on the open cone over it. This holds for each spin, and it contradicts section 1. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| Setting | `Analysis/ComplexRadius`, `SlowElectron` |
| §1 | `Analysis/ScalarFullSupport`, `ScalarFullContact`, `ScalarEscapeContact`, `Proofs/FullEscape`, `EscapeAmplitude` |
| §2 | `Statements/Continuation` |
| §3 | `Analysis/SectorBound`, `HolomorphicAverages`, `SectorContinuation` |
| §4 | `Analysis/RegionEquation`, `WeightedRegion`, `TurnedForm`, `FastCoordinates`, `TurnedSolution` |
| §5 | `Analysis/FastWeight`, `FastCuts`, `FastAbsorption`, `FastEstimate`, `FastScales`, `FastBound` |
| §6 | `Analysis/HalfDisc`, `RealScale` |
| §7 | `Analysis/LeadingBound` |

The statement is `NoCompleteEscape` in `Statements/Removal.lean`. The proof from Theorem A is `noCompleteEscape` in `Proofs/CompleteEscape.lean`. Theorem A is `FastContinuation`.
