# The ion at infinity

When electrons leave, the others are left in a localized eigenvector of their own, and a zero of the wave function stays. The proof uses the [escape data](escape.md) and the [two estimates](two-estimates.md). The notation is that of the [overview](README.md#notation).

## Statement

Let $`\Psi`$ be a localized eigenvector of $`H_n`$, $`n\ge1`$, with energy $`E`$. Take escape data of $`\Psi`$ with the rate $`D`$ and $`m`$ electrons that leave, and put $`q=n-m`$, $`L=E+\frac12D^2`$.

> **Lemma (ion at infinity).** If $`q=0`$, then $`L=0`$. If $`q\ge1`$, there is a localized eigenvector $`w`$ of $`H_q`$ with energy $`L`$. If $`\Psi`$ vanishes at a point $`p`$, so does $`w`$.

**Consequence.** Every localized eigenvector has $`E<0`$. Induct on $`n`$: $`L`$ is zero or the energy of a localized eigenvector with fewer electrons, so $`E=L-\frac12D^2<0`$.

## Setting

$`X`$ are the positions of the $`m`$ electrons that leave, $`r=|X|`$, and $`y`$ are the positions of the other $`q`$ electrons. The escape data give an open cone $`\mathcal C`$ of directions with two properties.

*Decay.* For every compact set $`K\subset\mathcal C`$ of unit vectors there is $`b>0`$ such that for every $`\epsilon>0`$
```math
e^{(D-\epsilon)r+b|y|}\Psi\in L^2\quad\text{over } X/r\in K .                                                    \tag{1}
```

*No better rate.* For every open cone $`\mathcal C'\subset\mathcal C`$, $`c>0`$ and $`\epsilon>0`$
```math
e^{(D+\epsilon)r}\Psi\notin L^2\quad\text{over } X\in\mathcal C',\ |y|<cr .                                       \tag{2}
```

Choose a unit vector $`\nu`$ and $`\kappa_1\le\frac12`$ such that $`K=\{|X|=1,\ \nu\cdot X\ge1-\kappa_1\}`$ lies in $`\mathcal C`$, then $`b`$ from (1), and put $`\lambda=b/4`$. The two estimates for $`K`$ and $`\lambda`$ give $`\beta`$ and $`a`$. Let $`\kappa=\min(\kappa_1,a^2/8)`$ and $`A=4/\kappa`$. The other parameters are chosen in the order $`\delta`$, $`R`$, $`\rho`$. Constants $`C`$ do not depend on them.

## 1. The weight and the cutoff

**Weight.** For $`\rho>0`$ let
```math
 f_\rho(X)=(1-A)\,r+A\,\nu\cdot X-2\big(\sqrt{\rho^2+r^2}-\rho\big),\qquad F=Dr+\delta f_\rho .
```
The first two terms are homogeneous of degree one in $`X`$, and the root is homogeneous of degree one in $`(\rho,X)`$. So $`|\partial^jf_\rho|\le Cr^{1-j}`$ for $`1\le j\le4`$, uniformly in $`\rho`$. Moreover
```math
 f_\rho\le2\rho-r,\qquad f_\rho\uparrow r-A(r-\nu\cdot X)\quad(\rho\to\infty).                                          \tag{3}
```

**Cutoff.** With $`|x|^2=r^2+|y|^2`$ let
```math
 \Omega=\{|x|\ge2R,\ \nu\cdot X\ge(1-\kappa)|x|\},\qquad T=\{|x|>4R,\ \nu\cdot X>(1-\tfrac\kappa2)|x|\}.
```
Let $`\varphi=\psi^2`$ be a smooth function of $`|x|`$ and $`\nu\cdot X`$ with bounded derivatives, zero outside $`\Omega`$ and one on $`T`$. In $`\Omega`$ we have $`r\ge R`$, $`X/r\in K`$ and $`|y|^2\le8\kappa r^2\le a^2r^2`$. So $`v=\varphi\Psi`$ fits the two estimates. Put
```math
 U=e^Fv,\qquad s=(H_n-E)v=-\nabla\varphi\cdot\nabla\Psi-\tfrac12\Delta\varphi\,\Psi .
```

**The source is bounded in $`\rho`$.** It lives in $`\Omega`$ outside $`T`$. If there $`|x|>4R`$, then $`\nu\cdot X\le(1-\frac\kappa2)(r+|y|)`$. As $`A\kappa/2=2`$, this gives $`f_\rho\le-r+A|y|`$. For $`\delta\le D`$ and $`A\delta\le b/4`$ we get outside $`T`$
```math
 F+\lambda|y|\le C_R+(D-\delta)r+\tfrac b2|y| .
```
By (1) and the energy estimate for $`\psi\,\nabla\Psi`$, the norm of $`\sqrt r\,e^{F+\lambda|y|}s`$ has a bound $`B(\delta,R)`$ that does not depend on $`\rho`$. For fixed $`\rho`$ the functions $`\sqrt r\,U`$ and $`e^{F+\lambda|y|}v`$ are in $`L^2`$, by (1) and $`f_\rho\le2\rho-r`$.

**The mass is not.** For fixed $`\delta`$ and $`R`$ the norm $`\|U\|`$ has no bound in $`\rho`$. Suppose it has one. By (3) and monotone convergence $`e^{Dr+\delta(r-A(r-\nu\cdot X))}\Psi\in L^2(T)`$. Where $`\nu\cdot X>(1-\frac\kappa8)r`$ and $`|y|<\frac\kappa4r`$, the exponent is at least $`(D+\frac\delta2)r`$, and for large $`r`$ these points are in $`T`$. This contradicts (2).

So for given $`\delta`$ and $`R`$ there is $`\rho`$ with $`B(\delta,R)\le\delta\|U\|`$.

## 2. The equation of the electrons that stay

Let $`T_q=H_q-L`$ act on $`y`$. For every $`\epsilon>0`$ there are $`\delta`$, $`R`$ and $`\rho`$ with
```math
 \|e^{\beta|y|}U\|\le C\|U\|,\qquad \|\nabla_XU\|\le\epsilon\|U\|,\qquad \|(T_q-\tfrac12\Delta_X)U\|\le\epsilon\|U\| .              \tag{4}
```
The first two are the two estimates. For the third let $`g=\nabla F`$ and let $`W_n(x)`$, $`W_q(y)`$ be the Coulomb energies. Then
```math
 (T_q-\tfrac12\Delta_X)U=-g\cdot\nabla_XU+cU+e^Fs,\qquad c=\tfrac12(|g|^2-D^2)-\tfrac12\Delta F-(W_n-W_q).
```
The electrons of $`X`$ have distances of the order $`r`$ from each other, from the electrons $`y`$ and from the nuclei. So $`|W_n-W_q|\le C/r`$ and $`|c|\le C(\delta+1/R)`$.

## 3. One slice

Let $`\zeta\ge0`$ be a test function with integral one, and for $`Z`$ in the space of $`X`$ let
```math
 w_Z(y)=\int\zeta(X-Z)\,U(X,y)\,dX .
```
By Fubini $`\int\|w_Z\|^2dZ`$ is the square of the norm of the average of $`U`$ over translations in $`X`$. This average differs from $`U`$ by at most $`C\|\nabla_XU\|\le C\epsilon\|U\|`$. So for small $`\epsilon`$
```math
 \int\|w_Z\|^2dZ\ge\tfrac14\|U\|^2 .
```
In the same way $`\int\|e^{\beta|y|}w_Z\|^2dZ\le C\|U\|^2`$. One integration by parts in $`X`$ gives
```math
 T_qw_Z=\int\zeta(X-Z)\,(T_q-\tfrac12\Delta_X)U\,dX-\tfrac12\int\nabla\zeta(X-Z)\cdot\nabla_XU\,dX ,
```
so $`\int\|T_qw_Z\|^2dZ\le C\epsilon^2\|U\|^2`$. Hence some $`Z`$ has $`w=w_Z\ne0`$ with
```math
 \|e^{\beta|y|}w\|\le C\|w\|,\qquad \|T_qw\|\le C\epsilon\|w\| .                                                        \tag{5}
```

## 4. The limit

Take $`w_k`$ with norm one and (5) for $`\epsilon_k\to0`$. If $`q=0`$, the $`w_k`$ are unit vectors in the finite-dimensional spin space and $`Lw_k\to0`$, so $`L=0`$. Let $`q\ge1`$. The energy bound is
```math
 \|u\|_{H^2}\le C\big(\|u\|+\|T_qu\|\big).                                                                             \tag{6}
```
By [local compactness](ground-states.md#2-local-compactness) a subsequence converges in $`L^2`$ over bounded sets, and by the weight in $`L^2`$. By (6) for the differences it converges in $`H^2`$. The limit $`w`$ has norm one, $`T_qw=0`$ and $`e^{\beta|y|}w\in L^2`$.

**Antisymmetry.** $`F`$ and $`\varphi`$ depend on $`|x|`$ and $`X`$ only. So all steps keep the antisymmetry in the electrons that stay. At the end take a nonzero component of $`w`$ in the spins of the other electrons.

**Zeros.** That $`\Psi`$ vanishes when one electron is at $`p`$ means that the integral of $`|\Psi|^2`$ over $`|x_j-p|<t`$ is $`o(t^3)`$. A bounded factor and an average over a bounded set of $`X`$ keep this, so it holds for $`w_k`$. For the limit use
```math
 \int_{|y_j-p|<t}|u|^2\le Ct^3\|u\|_{H^2}^2                                                                            \tag{7}
```
for $`u=w-w_k`$. *Proof of (7).* Let $`z=y_j-p`$ and $`G=z\,(|z|^2+t^2)^{-3/2}`$. Then $`\operatorname{div}G=3t^2(|z|^2+t^2)^{-5/2}`$, which is at least $`ct^{-3}`$ for $`|z|<t`$. Integrate $`\operatorname{div}G\,|u|^2`$ by parts, use $`|G|\le|z|^{-2}`$ and Hardy's inequality for $`u`$ and $`\nabla u`$. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/EscapeWeight`, `CutoffGradient`, `PatchCutoff`, `PatchSource`, `ConeGeometry`, `EscapePatch` |
| §2 | `Analysis/Interaction`, `FarResidual`, `Proofs/PatchEstimates`, and `exists_farState` in `Proofs/IonAtInfinity` |
| §3 | `Analysis/Translations`, `Slices`, `NearlyIon` |
| §4 | `Analysis/TraceBound`, `Limits`, `Compactness` |

The statement is `IonAtInfinity` in `Statements/Removal.lean`, and the proof is `ionAtInfinity` in `Proofs/IonAtInfinity.lean`. The consequence is `IsLocalizedEigenvector.energy_neg`.
