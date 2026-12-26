# A bound on shells

A localized eigenvector decays at every rate below its rate $`D`$. At the rate $`D`$ itself its norm over a shell of radius $`\varrho`$ grows at most like $`e^{C\varrho^{1/3}}`$. The page on [complete escape](complete-escape.md) uses this bound at real positions. The notation is that of the [overview](README.md#notation).

> **Theorem.** Let $`\Psi`$ be a localized eigenvector of $`H_n`$, $`n\ge1`$, let $`D>0`$, and let $`e^{\lambda|x|}\Psi\in L^2`$ for all $`\lambda<D`$. There is $`C`$ with
> ```math
>  \int_{\varrho\le|x|\le2\varrho}e^{2D|x|}|\Psi|^2\,dx\le e^{2C\varrho^{1/3}}\qquad(\varrho\ge1).
> ```

**The idea.** Use the [weighted identity](escape.md#the-weighted-identity) with a weight $`F`$ close to $`D|x|`$. The weight $`D|x|`$ itself has two defects. Its second derivative is zero along its gradient, so nothing pays for the errors. And it pushes an electron away from the origin that is near a nucleus, against an attraction that is not small. The first defect is removed by a small term, $`-A|x|^{1/3}`$. The second one is removed by a length that ignores each electron nearer to the origin than $`|x|^{2/3}`$. Both changes cost $`C|x|^{1/3}`$ in the exponent. All errors that are left have the order $`|x|^{-5/3}`$, and for large $`A`$ the small term pays for them. Neither the exchange symmetry nor a relation between $`D`$ and the energy enters.

## 1. A length that ignores slow electrons

Put
```math
 s=(1+|x|^2)^{1/6},\qquad T_j=s^4+|x_j|^2,\qquad \psi_j=1-\frac{s^8}{T_j^2},\qquad M=s^3-\frac12\sum_j\frac{s\,|x_j|^2}{T_j}.
```
So $`s^3=\sqrt{1+|x|^2}`$, and $`\psi_j`$ is between zero and one, small for $`|x_j|\ll s^2`$ and close to one for $`|x_j|\gg s^2`$. In this section $`C`$ depends only on $`n`$.

> **Lemma 1.**
> 1. $`\frac12s^3\le M\le s^3`$ and $`M\ge s^3-\frac n2s`$.
> 2. The gradient of $`M`$ has at the electron $`j`$ the value $`a_jx_j`$ with $`a_j=s^{-3}\psi_j+c`$ and a number $`c`$ that is the same for all electrons, $`|c|\le2ns^{-5}`$. Moreover $`|\nabla M|\le1+2n`$, and $`|\nabla M|\ge\frac12`$ if $`s\ge12n+2`$.
> 3. $`M''[w,w]\ge-16n\,s^{-5}|w|^2`$ for all $`w\in\mathbb R^{3n}`$.
> 4. The derivatives of $`M`$ of order $`k\le4`$ are at most $`Cs^{3-2k}`$.

*Proof.* *1.* The sum in $`M`$ is at most $`\sum_js^{-3}|x_j|^2\le s^3`$, and each of its terms is at most $`s`$.

*2.* We have $`M=s^3-\frac n2s+\frac12\sum_js^5/T_j`$ and $`\nabla s=x/3s^5`$. This gives the formula with
```math
 c=-\frac n{6s^5}+\sum_k\Big(\frac5{6sT_k}-\frac{2s^3}{3T_k^2}\Big),
```
and $`T_k\ge s^4`$ gives the bound for $`c`$. As $`|a_j|\le(1+2n)s^{-3}`$ and $`|x|\le s^3`$, the upper bound follows. For the lower bound use $`(1-\psi_j)|x_j|^2=s^8|x_j|^2/T_j^2\le\frac14s^4`$. So
```math
 |x|\,|\nabla M|\ge x\cdot\nabla M=\sum_ja_j|x_j|^2\ge\frac{|x|^2}{s^3}-\frac n4s-2ns\ge\frac12s^3\qquad(s\ge12n+2).
```

*3.* Primes are derivatives along $`w`$ at the point $`x`$, and $`p=x\cdot w`$. Then $`s'=p/3s^5`$, so $`|s'|\le s^{-2}|w|`$ and $`|s''|\le s^{-5}|w|^2`$, and $`(s^3)''=s^{-3}|w|^2-s^{-9}p^2`$. In
```math
 \frac12\Big(\frac{s^5}{T_j}\Big)''=\frac{(s^5)''}{2T_j}-\frac{5s^4s'T_j'}{T_j^2}+\frac{s^5(T_j')^2}{T_j^3}-\frac{s^5T_j''}{2T_j^2}
```
the second and the third term are $`s^5T_j^{-3}\big(T_j'-\frac52T_js'/s\big)^2`$ up to a term of the size $`s^3(s')^2/T_j`$. In the last term $`T_j''=(s^4)''+2|w_j|^2`$. By $`T_j\ge s^4`$ everything except the square and $`-s^5|w_j|^2/T_j^2=-s^{-3}(1-\psi_j)|w_j|^2`$ is at most $`Cs^{-5}|w|^2`$. So
```math
 M''[w,w]\ge s^{-3}\sum_j\psi_j|w_j|^2-s^{-9}p^2-Cs^{-5}|w|^2 .
```
Now $`\psi_j=|x_j|^2(|x_j|^2+2s^4)/T_j^2`$, and hence $`|x_j|^2\le(|x_j|^2+\frac12s^4)\,\psi_j`$. The inequality of Cauchy and Schwarz gives
```math
 p^2\le\Big(\sum_j|x_j||w_j|\Big)^2\le\sum_j\big(|x_j|^2+\tfrac12s^4\big)\sum_j\psi_j|w_j|^2\le\big(s^6+\tfrac n2s^4\big)\sum_j\psi_j|w_j|^2 .
```
So $`s^{-9}p^2`$ is at most the first term plus $`\frac n2s^{-5}|w|^2`$. Counting the constants gives $`16n`$.

*4.* Say that $`f`$ has the order $`m`$ if its derivatives of order $`k\le4`$ are at most $`Cm\,s^{-2k}`$. The orders of products multiply, and a power of a positive function $`f`$ of the order $`f`$ has the order of this power. The function $`1+|x|^2`$ has the order $`s^6`$, and $`T_j`$ has the order $`T_j`$, because $`|x_j|\le T_j^{1/2}\le T_j/s^2`$. So $`s^3`$, $`s`$ and $`s^5/T_j\le s`$ have the order $`s^3`$. $`\square`$

## 2. The weight

Let $`A\ge0`$, $`t=1+2A/D`$, $`\frac12D\le D'<D`$ and
```math
 F=D'M-A\,(M+t^3)^{1/3}.
```
Let $`Q(x)`$ be the sum of all $`|x_j-R_a|^{-1}`$ and all $`|x_j-x_k|^{-1}`$, $`j<k`$. From now on $`C`$ depends on the molecule, $`n`$ and $`D`$, and not on $`A`$ or $`D'`$. Numbers $`C_A`$ may depend on $`A`$ as well, and not on $`D'`$.

> **Lemma 2.** $`D'|x|-C_A(1+|x|)^{1/3}\le F\le D'(1+|x|)`$, $`|\nabla F|\le C`$ and $`F''[w,w]\ge-Cs^{-5}|w|^2`$. For every $`G`$ there are $`A`$, $`B`$ and $`K`$ that do not depend on $`D'`$ such that
> ```math
>  F''[\nabla F,\nabla F]-\tfrac14\Delta^2F-\nabla F\cdot\nabla W+Cs^{-5}(1+Q^2)
> ```
> is at least $`Gs^{-5}`$ for $`|x|\ge B`$, and at least $`-K`$ for $`|x|<B`$.

*Proof.* The bounds for $`F`$ follow from the first part of Lemma 1, since $`s\le(1+|x|)^{1/3}`$ and $`M+t^3\le(s+t)^3`$. Let $`v=(M+t^3)^{1/3}\ge t`$. Then
```math
 \nabla F=b\,\nabla M,\qquad F''[w,w]=b\,M''[w,w]+\frac{2A}{9v^5}(w\cdot\nabla M)^2,\qquad b=D'-\frac A{3v^2}.
```
By the choice of $`t`$ we have $`\frac14D\le b\le D`$. With Lemma 1 this gives the bounds for $`\nabla F`$ and $`F''`$.

*The gain.* If $`s\ge t`$ and $`s\ge12n+2`$, then $`v\le2s`$ and
```math
 \frac{2A}{9v^5}(\nabla F\cdot\nabla M)^2=\frac{2A}{9v^5}\,b^2|\nabla M|^4\ge\frac{D^2}{36864}\,A\,s^{-5}.
```

*The fourth derivatives.* By part 4 of Lemma 1, $`|\Delta^2M|\le Cs^{-5}`$. The function $`v`$ has the order $`v`$ with a constant that depends on $`A`$, and $`v\le(1+t)s`$. So $`A|\Delta^2v|\le C_As^{-7}`$. This is at most $`s^{-5}`$ for large $`s`$.

*The nuclei.* We have $`\psi_j|x_j|\le|x_j|^2/s^2`$. So the gradient of $`F`$ at the electron $`j`$ is at most $`D(|x_j|^2+2n|x_j|)s^{-5}`$: near a nucleus it is small. With $`d=|x_j-R_a|`$ and $`|x_j|\le d+|R_a|`$ the attraction by the nucleus $`a`$ contributes to $`\nabla F\cdot\nabla W`$ at most
```math
 Z_aD\,\frac{|x_j|^2+2n|x_j|}{d^2}\,s^{-5}\le C(1+d^{-2})s^{-5}.
```

*The electrons.* The pair $`j,k`$ contributes to $`\nabla F\cdot\nabla W`$
```math
 -\frac{b\,(a_jx_j-a_kx_k)\cdot(x_j-x_k)}{|x_j-x_k|^3}.
```
The number $`\psi_j`$ grows with $`|x_j|`$. So
```math
 (\psi_jx_j-\psi_kx_k)\cdot(x_j-x_k)\ge(\psi_j|x_j|-\psi_k|x_k|)(|x_j|-|x_k|)\ge0 .
```
The common part $`c`$ of $`a_j`$ and $`a_k`$ contributes at most $`2nD\,s^{-5}/|x_j-x_k|`$.

Together the expression in the lemma is at least $`(AD^2/36864-C)s^{-5}`$ for $`|x|\ge B`$ with a large $`B`$. Choose $`A`$ large. For $`|x|<B`$ the gain is not negative, and only the term $`-C_As^{-7}`$ is left. $`\square`$

## 3. The bound

Choose $`D'`$ and $`F`$ as in section 2, and put $`u=e^F\Psi`$. As $`D'<D`$, the functions $`u`$ and $`\nabla u`$ are in $`L^2`$, also with a slightly larger rate. So the weighted identity holds for $`\Psi`$ without an error from a cutoff. Its right side is zero. With Lemma 2 it gives
```math
 G\int_{|x|\ge B}s^{-5}|u|^2\le C\int s^{-5}\big(|\nabla u|^2+(1+Q^2)|u|^2\big)+K\int_{|x|<B}|u|^2 .                           \tag{1}
```
The energy estimate for the weight $`F-\frac52\log s`$, whose gradient is at most $`C`$, bounds $`\int s^{-5}|\nabla u|^2`$ by $`C\int s^{-5}|u|^2`$. Hardy's inequality for $`s^{-5/2}u`$ then bounds $`\int s^{-5}Q^2|u|^2`$ in the same way. So the first term on the right side of (1) is at most $`C_1\int s^{-5}|u|^2`$, where $`C_1`$ does not depend on $`G`$. Take $`G=C_1+1`$. This fixes $`A`$, $`B`$ and $`K`$, and
```math
 \int s^{-5}|u|^2\le(C_1+1+K)\int_{|x|<B}|u|^2\le(C_1+1+K)\,e^{2D(1+B)}\,\|\Psi\|^2 .
```
The right side does not depend on $`D'`$.

For $`\varrho\ge1`$ take $`D'=\max(\frac12D,D-\frac1\varrho)`$. On the shell $`\varrho\le|x|\le2\varrho`$ we have $`D|x|\le D'|x|+2\le F+C\varrho^{1/3}`$, and $`s^5\le C\varrho^{5/3}\le Ce^{C\varrho^{1/3}}`$. So the integral of $`e^{2D|x|}|\Psi|^2`$ over the shell is at most $`Ce^{C\varrho^{1/3}}\int s^{-5}|u|^2`$. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/ShellLength`, `ShellForces`, and `DerivativeOrder` for part 4 |
| §2 | `Analysis/ShellForces`, `Proofs/ShellWeights` |
| §3 | `Proofs/ShellBound` |

The statement is `ShellBound` in `Analysis/ShellBound.lean`.
