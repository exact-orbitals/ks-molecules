# Formal solutions

At the last removal the electrons that leave are described by a series in their inverse distance, and one electron stays. This page defines the series and constructs it from a localized eigenvector for which one electron stays. It is the border between the part of the proof about $`n`$ electrons and the part about one electron. The notation is that of the [overview](README.md#notation).

## The definition

**The equation.** $`k\ge1`$ electrons, the *tags*, are at the positions $`X=(x_1,\dots,x_k)`$, $`r=|X|`$, in the directions of an open cone $`\mathcal C`$ on which the $`x_i`$ are nonzero and distinct. One electron is at $`y`$. Let $`D>0`$ be the rate of the tags and $`b<0`$ a [level](one-electron.md#statement) of $`h=-\frac12\Delta-V`$ with the space $`W_b`$ of eigenfunctions. $`M_j(X,y)`$ is the part of degree $`-j-1`$ in $`X`$ of the Coulomb energy of the tags, that is of
```math
 -\sum_iV(x_i)+\sum_i\frac1{|x_i-y|}+\sum_{i<i'}\frac1{|x_i-x_{i'}|} .
```
With the sum $`Z`$ of the charges the exponent of the tags is
```math
 \gamma=\frac{3k-1}2+\frac rDM_0,\qquad M_0=-(Z-1)\sum_i\frac1{|x_i|}+\sum_{i<i'}\frac1{|x_i-x_{i'}|} .
```
It depends only on the direction of $`X`$. As on the page on the [expansion](expansion.md#statement), let
```math
 A_1=D\Big(\partial_r+\frac{3k-1}{2r}\Big)+M_0,\qquad A_2=-\tfrac12\Delta_X+M_1,\qquad A_p=M_{p-1}\quad(p\ge3).
```

**Definition.** Let $`\kappa`$ be a real function on $`\mathcal C`$, the *phase*. A *formal solution* of the tags with the rate $`D`$, the level $`b`$ and the phase $`\kappa`$ is a sequence of functions $`B_i(l,\lambda,X)`$, $`i\ge0`$, with values in the functions of $`y`$, and with four properties.

1. $`B_i`$ is a polynomial in $`l`$ and $`\lambda`$. Its coefficients are smooth on $`\mathcal C`$ and homogeneous of degree zero in $`X`$. Their values lie in a finite-dimensional space of continuous functions of $`y`$ that are in $`H^2`$ with an exponential weight.
2. $`B_0`$ does not depend on $`l`$ and $`\lambda`$, and $`0\ne B_0(X)\in W_b`$ for all $`X\in\mathcal C`$.
3. $`B_i(l,\lambda,X)(0)=0`$ for all $`i`$, $`l`$, $`\lambda`$ and $`X`$.
4. The formal equation (1) holds.

The formal equation is, for $`\Phi_i=e^{-l\gamma+\lambda\kappa}\,r^{-i-\gamma}B_i(l+\log r,\lambda,X)`$,
```math
 (h-b)\Phi_J+\sum_{i<J}A_{J-i}\Phi_i=0\qquad\text{for all }J\ge0,\ l,\lambda\in\mathbb R,\ X\in\mathcal C .                    \tag{1}
```
So for every $`\lambda`$ the series
```math
 e^{-Dr+\lambda\kappa}\,r^{-\gamma}\sum_{i\ge0}r^{-i}B_i(\log r,\lambda,X)
```
solves the equation of the tags and the electron at $`y`$ order by order, for the energy $`b-\frac12D^2`$. As in the expansion, $`l`$ stands for a change of the unit of length.

There are two forms, one for each case of the last removal.

**Group solutions.** A *group solution* at the level $`b`$ is a formal solution of $`k\ge2`$ tags with the phase $`\kappa=\gamma`$.

**Single solutions.** A *single solution* at the level $`b`$ describes one tag $`x\in\mathbb R^3`$ that leaves after $`m\ge1`$ other electrons at $`X=(X_1,\dots,X_m)`$. Given are rates $`D,d>0`$ and a nonempty open set $`\mathcal W`$ of pairs $`(X,x)`$, invariant under multiplication of $`X`$ and of $`x`$ by positive numbers. On $`\mathcal W`$ the blocks $`X_i`$ are nonzero and distinct, $`x\ne0`$, and
```math
 \kappa_X(x)=\sum_{i=1}^m\Big|\frac{D}{|X|}X_i-\frac d{|x|}x\Big|^{-1}
```
is finite with $`\nabla_x\kappa_X\ne0`$. For each $`X`$ there is a formal solution of the one tag $`x`$ with the rate $`d`$, the level $`b`$ and the phase $`\kappa_X`$, on the cone of all $`x`$ with $`(X,x)\in\mathcal W`$. The level is the same for all $`X`$.

> **Proposition.** Let $`\Psi`$ be a localized eigenvector of $`n\ge3`$ electrons that vanishes at the origin, with escape data for which $`q`$ electrons stay.
>
> 1. If $`q=1`$, there is a group solution at some level $`b<0`$.
> 2. If $`q=2`$, there is a single solution at some level $`b<0`$.

The first part is proved below. The second part needs a second expansion, and its proof is the page on the case that [two electrons stay](second-removal.md).

## One electron stays

Let $`q=1`$. Then $`m=n-1\ge2`$ electrons leave. Let $`D`$ be their rate, $`\mathcal C`$ the cone of the escape data, $`E`$ the energy of $`\Psi`$ and $`L=E+\frac12D^2`$. By the [lemma on the ion](ion-at-infinity.md#statement) $`L`$ is the energy of a localized eigenvector of one electron, so $`L<0`$ by the consequence there.

**The expansion.** Each spin component $`\Psi_\sigma`$ solves its equation without a source and has the weight that the theorem on the [expansion](expansion.md#statement) asks for. So this theorem gives functions $`F_{\sigma,s}(l,X)`$, $`s\ge0`$, for $`\Psi_\sigma`$ with the grade zero. The coefficients $`F_{\sigma,0}`$ do not depend on $`l`$ and have values in the space $`W`$ of the localized solutions of $`(h-L)w=0`$.

**A first coefficient is not zero.** Suppose $`F_{\sigma,0}=0`$ on $`\mathcal C`$ for all $`\sigma`$. Then all $`F_{\sigma,s}`$ are zero. Otherwise let $`s\ge1`$ be the least index with $`F=F_{\sigma,s}\ne0`$. The formal equation of the order $`s`$ says $`(h-L)F=0`$, so $`F`$ has values in $`W`$. The one of the order $`s+1`$, in the inner product with the functions in $`W`$, says $`D(\partial_l-s)F=0`$. A polynomial in $`l`$ with this property is zero, a contradiction. So all expansions vanish on $`\mathcal C`$, and by the third part of the theorem all $`\Psi_\sigma`$ decay faster: over each compact set of directions they have a weight $`e^{(D+c)r}`$ with $`c>0`$. The escape data exclude this, because they have [no better rate](escape.md#statement).

**The formal solution.** Fix $`\sigma`$ and $`X_0\in\mathcal C`$ with $`F_{\sigma,0}(X_0)\ne0`$, and write $`F_s=F_{\sigma,s}`$. The functions of $`y`$ in all $`F_s`$ are in $`H^2(\mathbb R^3)`$, so they are continuous. Take a point $`y_0`$ with $`F_0(X_0)(y_0)\ne0`$, and make $`\mathcal C`$ smaller, to the open cone of all $`X`$ with $`F_0(X)(y_0)\ne0`$. The values of $`F_0`$ are nonzero functions in $`W`$, so $`b=L`$ is a level. Put
```math
 B_i(l,\lambda,X)=F_i(l-\lambda,X).
```

1. A power of $`l-\lambda`$ is a polynomial in $`l`$ and $`\lambda`$.
2. $`F_0`$ does not depend on $`l`$, so $`B_0=F_0`$ depends neither on $`l`$ nor on $`\lambda`$.
3. $`\Psi`$ vanishes when the electron that stays is at the origin. By the first part of the theorem the functions of $`y`$ in $`F_i`$ do the same. They are continuous, so they are zero at the origin.
4. With $`\kappa=\gamma`$ we have $`\Phi_i=e^{-(l-\lambda)\gamma}\,r^{-i-\gamma}F_i(l-\lambda+\log r,X)`$. This is the function $`\Phi_{\sigma,i}`$ in the [formal equation](expansion.md#statement) of the expansion, at $`l-\lambda`$ in place of $`l`$. That equation holds for all $`l`$. So (1) holds for all $`l`$ and $`\lambda`$. $`\square`$

So $`\lambda`$ is a change of the unit of length. It does not change the equation, and it multiplies the solution by $`e^{\lambda\gamma}`$, where $`\gamma`$ depends on the direction.

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| The definition | `FormalSolutions` |
| The expansion | `Analysis/FreeConeSystem` |
| A first coefficient is not zero | `Analysis/LeadingCoefficient`, `EscapeNoFaster` |
| The formal solution | `Analysis/CartesianLogCoefficient`, `LogShiftPolynomial`, `GroupFormalization` |

The statements are `GroupFromOne` and `SingleFromTwo` in `Statements/Expansion.lean`. The proof of the first is `groupFromOne` in `Proofs/GroupFromOne.lean`. The second belongs to the page on the case that [two electrons stay](second-removal.md).
