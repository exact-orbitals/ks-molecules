# Two estimates with weights

In a cone of directions in which electrons leave, two things hold with a weight close to the exponential rate: the other electrons stay near the nuclei, and the wave function varies slowly with the positions of the electrons that leave. The notation is that of the [overview](README.md#notation). The electrons need no exchange symmetry on this page.

## Setting

$`X`$ are the positions of the $`m\ge1`$ electrons that leave, $`r=|X|`$, $`\omega=X/r`$, and $`y`$ are the positions of the other $`q`$ electrons. Fix $`D>0`$, a real $`L`$ and a compact set $`K`$ of directions with nonzero distinct blocks. Let $`f(X)`$ be smooth for $`X\ne0`$, and let $`v\in H^2`$ be zero unless $`\omega\in K`$, $`r\ge R`$ and $`|y|\le ar`$. For these $`X`$ let $`|\partial^jf|\le\delta r^{1-j}`$, $`1\le j\le4`$. Put
```math
 F=Dr+f(X),\qquad U=e^Fv,\qquad s=(H_n-L+\tfrac12D^2)v .
```
For small $`a`$ the electrons of $`X`$ have distances at least $`cr`$ from each other, from the electrons $`y`$ and from the nuclei. So the terms of the Coulomb energy $`W`$ that contain $`X`$ have gradients at most $`Cr^{-2}`$ on the support of $`v`$. Constants $`C`$ do not depend on $`\delta`$, $`R`$, $`f`$ and $`v`$.

> **Slow variation.** Let $`\sqrt r\,U\in L^2`$. For small $`a`$ and $`\delta`$ and large $`R`$
> ```math
>  \|\nabla_XU\|^2\le C(\delta+1/R)\|U\|^2+C\|\sqrt r\,e^Fs\|^2 .
> ```

> **The electrons that stay.** For $`\lambda>0`$ there are $`\beta>0`$, $`a`$, $`\delta`$, $`R_0`$ and $`C`$ such that for $`R\ge R_0`$, if $`e^{F+\lambda|y|}v\in L^2`$,
> ```math
>  \|e^{\beta|y|}U\|\le C\big(\|U\|+\|e^{F+\lambda|y|}s\|\big).
> ```

**Two facts.** Let $`\Phi`$ be a smooth weight with bounded derivatives on the support of $`v`$, $`g=\nabla\Phi`$, $`u=e^\Phi v`$ and $`\mathcal Au=g\cdot\nabla u+\frac12\Delta\Phi\,u`$. Then the [weighted identity](escape.md#the-weighted-identity) and $`2ab\le a^2+b^2`$ give
```math
 \|\mathcal Au\|^2+\int\mathcal D\le\|e^\Phi s\|^2,\qquad
 \mathcal D=\Phi''[\nabla u,\nabla\bar u]+\big(\Phi''[g,g]-\tfrac14\Delta^2\Phi-g\cdot\nabla W\big)|u|^2 .               \tag{1}
```
The form bound of the attraction gives, with $`C`$ depending on $`\sup|g|`$ only,
```math
 \int|\nabla u|^2\le C\big(\|u\|^2+\|e^\Phi s\|^2\big).                                                                  \tag{2}
```

## 1. Slow variation

Take $`\Phi=F+\frac12\log r`$, so $`u=\sqrt r\,U`$. Up to factors $`O(\delta+1/r)`$, the matrix $`\Phi''`$ is $`D(1-\omega\omega^t)/r`$ and $`\mathcal A`$ is $`D\partial_r`$. All terms with $`|u|^2`$ are $`O((\delta+1/R)/r)`$. So $`\Phi''`$ controls the gradient across $`\omega`$, and $`\mathcal A`$ controls the derivative along $`\omega`$. For small $`\delta`$ and large $`R`$ this gives at every point
```math
 \frac D{2r}|\nabla_Xu|^2\le|\mathcal Au|^2+\mathcal D+C(\delta+1/R)\frac{|u|^2}r .
```
Integrate, and use (1) and $`|u|^2/r=|U|^2`$. As $`|\nabla_XU|^2\le\frac2r|\nabla_Xu|^2+\frac1{r^2}|U|^2`$, the claim follows. $`\square`$

## 2. The weight for the electrons that stay

Let $`\kappa=\lambda/2`$ and
```math
 N=\Big(1+\sum_j|y_j|^4\Big)^{1/4},\qquad \Phi=F+\kappa\,(N-\sqrt N)+D\,\frac{N^2}r .
```
$`N`$ is convex, $`N\le1+|y|\le CN`$, $`|\nabla N|\le1`$, $`|\partial^jN|\le CN^{1-j}`$, and $`|\nabla N|\ge\sigma>0`$ for $`N\ge2`$. The block $`j`$ of $`\nabla N`$ is $`|y_j|^2y_j/N^3`$. This has two uses.

- *Repulsion.* The map $`y_j\mapsto|y_j|^2y_j`$ is monotone. So the repulsion between two electrons of $`y`$ has the good sign in (1) at every point.
- *Attraction.* A nucleus at $`P`$ contributes at most $`C\big(N^{-2}+N^{-3}|y_j-P|^{-2}\big)|u|^2`$.

Let $`\theta>0`$ be small, with $`D\theta\le\kappa`$. For small $`a`$ and large $`R`$ we have $`N\le\theta r`$ on the support of $`v`$.

**The second derivative.** Where $`N\le r`$, for every vector $`w`$ with the part $`w_X`$ in $`X`$
```math
 \Phi''[w,w]\ge\frac\kappa4N^{-3/2}(\partial_wN)^2+\frac{2D}{r^3}\big(r\,\partial_wN-N\,\partial_wr\big)^2
   -\frac{C\delta}r|w_X|^2 .                                                                                            \tag{3}
```
The first term comes from $`-\sqrt N`$. The second comes from $`N^2/r`$, whose negative part $`-DN^2r''/r^2`$ is covered by $`Dr''`$. Now let $`w=g`$ and $`N\ge2`$. Then $`\partial_gN\ge\frac\kappa2\sigma^2`$, and $`|\partial_gr|\le C`$. For small $`\theta`$ the bracket is at least $`\frac\kappa4\sigma^2r`$. So with some $`c_1>0`$
```math
 \Phi''[g,g]\ge c_1\big(N^{-3/2}+r^{-1}\big)-C\big(N^{-2}+\delta/r\big).
```
The term $`DN^2/r`$ is needed: $`Dr`$ is flat in the direction $`\omega`$, and the errors from $`f`$ have the order $`\delta/r`$.

**At every point.** With $`h=\sum_{j,P}|y_j-P|^{-2}`$, summed over the nuclei $`P`$,
```math
 c_1\big(N^{-3/2}+r^{-1}\big)|u|^2\le\mathcal D+\frac{C\delta}r|\nabla_Xu|^2
   +C\big(\delta r^{-1}+r^{-2}+N^{-2}+N^{-3}h\big)|u|^2 .                                                              \tag{4}
```

## 3. The integral

Put $`I_1=\int N^{-3/2}|u|^2`$, $`I_2=\int r^{-1}|u|^2`$ and $`S=\|e^\Phi s\|^2`$. Use (2) for the weights $`\Phi-\frac32\log N`$ and $`\Phi-\frac12\log r`$, and Hardy's inequality in $`y_j`$ for the first one:
```math
 \int N^{-3}h|u|^2\le C\Big(\int N^{-3}|u|^2+S\Big),\qquad \int r^{-1}|\nabla_Xu|^2\le C(I_2+S).
```
Integrate (4) and use (1):
```math
 c_1(I_1+I_2)\le CS+C(\delta+1/R)I_2+C\int N^{-2}|u|^2 .
```
Let $`\epsilon>0`$. For $`N\ge\epsilon^{-2}`$ we have $`N^{-2}\le\epsilon N^{-3/2}`$. For $`N\le\epsilon^{-2}`$ we have $`\Phi\le F+C_\epsilon`$, so $`|u|\le e^{C_\epsilon}|U|`$. Choose first $`\epsilon`$ small, then $`\delta`$ small, then $`R`$ large. This gives $`I_1\le C(S+\|U\|^2)`$.

On the support of $`v`$ we have $`DN^2/r\le\kappa N`$. So $`\Phi\le F+2\kappa N\le F+\lambda(1+|y|)`$, and $`S\le C\|e^{F+\lambda|y|}s\|^2`$. The same bound shows that $`u\in L^2`$. For small $`\beta>0`$ also $`e^{2\beta|y|}\le CN^{-3/2}e^{2\kappa(N-\sqrt N)}`$, so $`\|e^{\beta|y|}U\|^2\le CI_1`$. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| Setting | `Analysis/FarRegion` |
| (1), (2) | `Analysis/WeightedInequality`, `WeightedEnergy` |
| §1 | `Analysis/Homogeneous`, `RadialWeight`, `FarWeight`, `Proofs/SlowVariation` |
| §2 | `Analysis/QuarticNorm`, `StayingWeight`, `Proofs/StayingEstimate` through `exists_staying_pointwise` |
| §3 | `Proofs/StayingEstimate` from `exists_energy_add` on |

The statements are `StayingEstimate` and `SlowVariation` in `Statements/Removal.lean`.
