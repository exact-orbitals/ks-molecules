# The density of a ground state is regular

The proof needs no regularity theory for elliptic equations and no partition of the configurations. The notation is that of the [overview](README.md#notation).

## Statement

Let $`E_n<E_{n-1}`$, and let $`\rho`$ be the density of a ground state of $`n\ge1`$ electrons, pure or mixed. Then $`\rho`$ has a representative with these properties. It is Lipschitz and not negative, and its integral is $`n`$. $`\sqrt\rho`$ is in $`H^1`$. With the attraction $`V(y)=\sum_aZ_a/|y-R_a|`$ of the nuclei, $`\Delta\rho+4V\rho`$ is locally bounded. $`\rho`$ is smooth off the nuclei.

If $`\rho(p)=0`$, then every ground state with a positive weight in $`\rho`$ vanishes at $`p`$.

The proof uses only that all ground states have the same energy $`E`$.

## 1. One solution for a mixture

Let $`\rho=\sum_kw_k\rho_k`$, where $`\rho_k`$ is the density of the ground state $`\Psi_k`$. Put $`u=(\sqrt{w_k}\,\Psi_k)_k`$. This is one function on $`\mathbb R^{3n}`$ with values in the Hilbert space of square-summable sequences, and
```math
 \rho(y)=\sum_j\int_{x_j=y}|u|^2 .
```
The kinetic energies of the $`\Psi_k`$ have a common bound, so $`u\in H^1`$. The equation holds for every component:
```math
 \Delta u=2(W-E)u,                                                                                \tag{1}
```
where $`W`$ is the Coulomb energy. By Hardy's inequality $`Wu\in L^2`$, so $`u\in H^2`$. The rest of the proof treats a function $`u\in H^2`$ with values in a Hilbert space that solves (1). $`\langle\cdot,\cdot\rangle`$ is the real part of the inner product.

## 2. Bounds near one position

A function $`f\in L^1(\mathbb R^{3n})`$ is *ball bounded* for electron $`j`$ if for some $`B`$, all centers $`c`$ and all $`r>0`$
```math
 \int_{|x_j-c|<r}|f|\le Br^3 .
```
By Lebesgue's differentiation theorem the integral of $`f`$ over the other electrons is then a bounded function of $`x_j`$.

**The poles are removed.** A pole of $`W`$ belongs to a relative position $`y`$: $`x_i-R_a`$ with $`\kappa=Z_a`$, or $`x_i-x_k`$ with $`\kappa=-\frac12`$. The factor $`f=1+\kappa(1-e^{-|y|})`$ lies between two positive constants and has a bounded gradient. $`\Delta f`$ is $`2s\kappa/|y|`$ plus a bounded function, with $`s=1`$ for a nucleus and $`s=2`$ for two electrons. So the product $`w`$ of $`u`$ with all these factors is in $`H^2`$ and satisfies
```math
 |\Delta w|\le C(|w|+|\nabla w|) .                                                                \tag{2}
```

**The gradient is ball bounded.** Let $`y`$ be the position of electron $`j`$ from $`c`$, and $`G=(|y|^2+r^2)^{-1/2}`$. Then $`-\Delta G=3r^2G^5`$, which is at least $`\frac12r^{-3}`$ for $`|y|<r`$, and $`|\nabla G|\le G^2`$. Two integrations by parts give the following inequality. The term $`-2\int G|D^2w|^2`$ on the right is left out.
```math
 -\int\Delta G\,|\nabla w|^2\le2\int G|\Delta w|^2+2\int\langle\nabla G\cdot\nabla w,\Delta w\rangle .
```
By (2) and $`2G\le1+G^2`$ the right side is at most $`C\int(1+G^2)(|w|^2+|\nabla w|^2)`$. Since $`G\le1/|y|`$, Hardy's inequality for $`w`$ and for $`\nabla w`$ bounds it by $`C\|w\|_{H^2}^2`$, for all $`c`$ and $`r`$. The same weight in $`\int\Delta G|w|^2=2\int G(\langle w,\Delta w\rangle+|\nabla w|^2)`$ treats $`|w|^2`$. So $`|w|^2+|\nabla w|^2`$ is ball bounded, and so is $`|u|^2+|\nabla u|^2`$.

**The energy without one electron.** $`(W+V(x_j))|u|^2`$ is ball bounded for electron $`j`$. For each of its poles is a pole in the position of another electron $`x_k`$. Hardy's inequality in $`x_k`$ holds for almost all values of the other positions. Its integral over $`|x_j-c|<r`$ and the bound for $`|u|^2+|\nabla u|^2`$ give the claim.

## 3. Lipschitz, the root and the Laplacian

For a test function $`\eta`$ on $`\mathbb R^3`$, integration by parts and (1) give, in the sense of distributions,
```math
 \nabla\rho=\sum_j\int_{x_j=y}2\langle u,\nabla_ju\rangle,\qquad
 \Delta\rho+4V\rho=\sum_j\int_{x_j=y}\Big(4\big(W+V(x_j)-E\big)|u|^2+2|\nabla u|^2\Big) .
```
By section 2 both right sides are bounded. So $`\rho`$ has a Lipschitz representative. With the inequality of Cauchy and Schwarz, $`|\nabla\rho|^2\le4\rho\,t`$ with $`t=\sum_j\int_{x_j=y}|\nabla_ju|^2`$, which is integrable. So $`\sqrt{\rho+\epsilon}`$ is bounded in $`H^1`$ up to the constant $`\sqrt\epsilon`$, and $`\epsilon\to0`$ gives $`\sqrt\rho\in H^1`$.

## 4. Derivatives along a common shift

Let $`\xi`$ be a test function on $`\mathbb R^3`$ with $`\xi(R_a)=0`$ for all nuclei. For $`c=1,2,3`$ let
```math
 L_c=\sum_k\xi(x_k)\,\partial_{k,c} .
```
This field shifts all electrons at once. Let $`a`$ and $`b`$ be the positions of two electrons, or of an electron and a nucleus. The shift of a nucleus is $`\xi(R_a)=0`$, so in both cases
```math
 L_c\frac1{|a-b|}=\frac1{|a-b|}\,s(a,b),\qquad s(a,b)=-\frac{(\xi(a)-\xi(b))\,(a-b)_c}{|a-b|^2},
```
and $`s`$ is bounded. The bounded functions that arise from sums, products and further derivatives have the same property: they are polynomials in values of test functions, in difference quotients $`(\zeta(a)-\zeta(b))/|a-b|`$ and in the components of $`(a-b)/|a-b|`$. So all derivatives of $`W`$ along the fields are sums of poles times bounded functions of this class.

**Claim.** If $`v\in H^2`$, $`\Delta v=2(W-E)v+q`$, and $`q`$ has $`k`$ derivatives along the fields in $`L^2`$, then $`v`$ has $`k`$ derivatives along the fields in $`H^2`$.

*Proof.* By induction on $`k`$, for all $`v`$ and $`q`$ at once. For $`k=0`$ there is nothing to prove. For the step, the claim for $`k`$ gives $`k`$ derivatives of $`v`$ in $`H^2`$. The field and a partial derivative commute up to partial derivatives of the first order:
```math
 [\partial_{p,d},L_c]=(\partial_d\xi)(x_p)\,\partial_{p,c} .
```
So $`w=L_cv`$ satisfies $`\Delta w=2(W-E)w+q'`$ with
```math
 q'=2(L_cW)\,v+L_cq+\sum_{p,d}\Big(2(\partial_d\xi)(x_p)\,\partial_{p,d}\partial_{p,c}v+(\partial_d^2\xi)(x_p)\,\partial_{p,c}v\Big) .
```
First $`w\in H^2`$: it is in $`H^1`$, and the right side is in $`L^2`$ by Hardy's inequality and $`v\in H^2`$. Next, $`q'`$ has $`k`$ derivatives along the fields in $`L^2`$. For the last sum this holds because $`v`$ has $`k`$ derivatives in $`H^2`$. For the first term it follows from Hardy's inequality and the form of the derivatives of $`W`$. For $`L_cq`$ it is the assumption. So the claim for $`k`$ applies to $`w`$. $`\square`$

With $`q=0`$, all derivatives of $`u`$ along the fields are in $`H^2`$.

## 5. Smooth off the nuclei

Let $`x_0`$ be a point that is not a nucleus. Take $`\xi`$ as above with $`\xi=1`$ near $`x_0`$. For a test function $`\varphi`$ with $`\xi=1`$ on its support, $`f\in H^1`$, $`\kappa\in\mathbb R^3`$ and $`\theta\in\mathbb R`$ put
```math
 I(\varphi,f;\theta)=\int\cos(\kappa\cdot x_j+\theta)\,\varphi(x_j)\,|f|^2 .
```

**Claim.** Let $`\varphi`$ be any test function with $`\xi=1`$ on its support. If $`f`$ has $`m`$ derivatives along the fields in $`H^1`$, then $`|\kappa|^m|I(\varphi,f;\theta)|\le C`$ for all $`\kappa`$ and $`\theta`$.

*Proof.* By induction on $`m`$, for all $`\varphi`$ and $`f`$ at once. For $`\varphi(x_j)\ne0`$ the field $`L_c`$ moves electron $`j`$ by the unit vector $`c`$. The divergence of $`L_c`$ is $`\sum_k(\partial_c\xi)(x_k)`$. With $`h=L_cf+\frac12\sum_k(\partial_c\xi)(x_k)f`$, integration by parts gives
```math
 \kappa_c\,I(\varphi,f;\theta+\tfrac\pi2)=-I(\partial_c\varphi,f;\theta)-\tfrac12I(\varphi,f+h;\theta)+\tfrac12I(\varphi,f-h;\theta) ,
```
because $`4\langle f,h\rangle=|f+h|^2-|f-h|^2`$. The functions $`f`$ and $`f\pm h`$ have $`m-1`$ derivatives along the fields in $`H^1`$, and the support of $`\partial_c\varphi`$ is in that of $`\varphi`$. So the claim for $`m-1`$ applies to the right side. $`\square`$

Now let $`\varphi=1`$ near $`x_0`$. The sum of $`I(\varphi,u;\theta)`$ over $`j`$ is the integral of $`\cos(\kappa\cdot y+\theta)\,\varphi(y)\rho(y)`$. So the Fourier transform of the continuous function $`\varphi\rho`$ decays faster than every power. By Fourier inversion $`\varphi\rho`$ is smooth, and $`\rho`$ is smooth near $`x_0`$.

## 6. A zero of the density

Let $`\rho=\sum_kw_k\rho_k`$ be continuous with $`\rho(p)=0`$, and let $`w_k>0`$. For every electron $`j`$
```math
 w_k\int_{|x_j-p|<t}|\Psi_k|^2\le\int_{|y-p|<t}\rho\,dy=o(t^3)\qquad(t\to0).
```
So $`\Psi_k`$ vanishes at $`p`$.

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/Mixture` |
| §2 | `Analysis/SecondOrder`, `GradientIdentity`, `RelativeRadial`, `PoleRemoval`, `SolutionBounds` |
| §3 | `Analysis/OnePoint`, `BoundedGradient`, `DensityEquations` |
| §4 | `Analysis/Fields`, `PairFunctions`, `FieldRegularity` |
| §5 | `Analysis/Waves`, `SmoothDensity`, `Proofs/DensityRegular` |
| §6 | `ZeroOfDensity` |
