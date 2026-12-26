# Ground states below the ionization threshold

This page proves statements 1, 2 and 3 of [STATEMENT.md](../STATEMENT.md). A molecule with $`N=n+1`$ electrons and $`E_N<E_n`$ has a ground state, no infinite family of its ground states is orthonormal, and all its ground states decay exponentially at one rate.

A *state* $`s`$ of $`N`$ electrons is an antisymmetric function $`\psi_\sigma(x)`$ in $`H^1`$, with the spins $`\sigma`$ and the positions $`x=(x_1,\dots,x_N)`$. Its norm and its energy are
```math
\|s\|^2=\sum_\sigma\int|\psi_\sigma|^2,\qquad
\mathcal E(s)=\sum_\sigma\int\Bigl(\tfrac12|\nabla\psi_\sigma|^2+U|\psi_\sigma|^2\Bigr),\qquad
U(x)=-\sum_j V(x_j)+\sum_{j<k}\frac1{|x_j-x_k|},
```
where $`V(y)=\sum_a Z_a/|y-R_a|`$. For a real number $`E`$ the *excess* is $`q(s)=\mathcal E(s)-E\|s\|^2`$. It is a quadratic form, and it is not negative if $`E\le E_N`$.

## 1. Two bounds for the energy

Hardy's inequality for one electron, $`\int|f|^2/|y-R|^2\le4\int|\nabla f|^2`$, and $`2ab\le\varepsilon a^2+b^2/\varepsilon`$ give for every $`\varepsilon>0`$ a constant $`C`$ with
```math
\int V(x_j)\,|\psi|^2\le\varepsilon\int|\nabla_j\psi|^2+C\int|\psi|^2 .
\tag{1.1}
```
The same holds for each repulsion $`1/|x_j-x_k|`$, with $`x_k`$ in place of the nucleus. So there is a constant $`C`$ with
```math
\|\nabla s\|^2\le4\,q(s)+C\|s\|^2,\qquad q(s)\le C\bigl(\|\nabla s\|^2+\|s\|^2\bigr)
\tag{1.2}
```
for all states $`s`$, with a constant that depends on $`E`$. The first bound also shows that $`E_N`$ is finite.

## 2. Local compactness

**Lemma 1.** *A sequence $`f_k`$ that is bounded in $`H^1(\mathbb R^d)`$ has a subsequence that converges in $`L^2`$ on every ball.*

*Proof.* A subsequence converges weakly in $`L^2`$ together with its gradients. Let $`h_k`$ be its difference from the limit. This sequence tends weakly to zero and is bounded in $`H^1`$, by $`B`$ say. Take a smooth function $`\zeta\ge0`$ with integral one and support in the ball of radius $`r`$, and the average $`\bar h_k(x)=\int\zeta(z)h_k(x+z)\,dz`$. For every $`x`$ it tends to zero, since $`h_k`$ tends weakly to zero, and it is bounded by a constant that depends on $`\zeta`$ and $`B`$ only. By dominated convergence it tends to zero in $`L^2`$ on every ball. The average differs from $`h_k`$ little, for all $`k`$ at once: $`\|\bar h_k-h_k\|_2\le C_d\,r\,\|\nabla h_k\|_2\le C_d\,r\,B`$. Take $`r`$ small first and then $`k`$ large. ∎

## 3. One electron far away

**Lemma 2.** *Let $`E'\le E_n`$ and $`\eta>0`$. There are $`C`$ and $`R`$ such that for every state $`s`$ of $`n+1`$ electrons, every electron $`j`$ and every bounded smooth function $`f`$ of $`x_j`$ with bounded gradient*
```math
(E'-\eta)\,\|f s\|^2\le\mathcal E(fs)+C\sum_\sigma\int_{|x_j|<R}|f\psi_\sigma|^2 .
```

Here $`fs`$ need not be antisymmetric in electron $`j`$, and its energy is the integral above.

*Proof.* For almost every fixed $`x_j`$ and every spin of electron $`j`$, the function $`\psi`$ of the other electrons is a state of $`n`$ electrons, so its energy is at least $`E'`$ times the square of its norm. Multiply by $`f(x_j)^2`$ and integrate over $`x_j`$. This bounds the part of $`\mathcal E(fs)`$ that belongs to the other electrons from below by $`E'\|fs\|^2`$. The repulsion between electron $`j`$ and the others is not negative. The rest is $`\tfrac12\|\nabla_j(fs)\|^2-\sum_\sigma\int V(x_j)|f\psi_\sigma|^2`$. In the ball of a small radius $`\varrho`$ about a nucleus $`1/|y-R_a|\le\varrho/|y-R_a|^2`$, so by Hardy's inequality the kinetic energy bounds this part of the attraction. Elsewhere $`V`$ is bounded, and outside a large ball it is at most $`\eta`$. ∎

## 4. Exponential tails

Let $`t_j=\sqrt{1+|x_j|^2}`$, and for $`r,L>0`$ let
```math
w_j=\exp\Bigl(r\,\frac{L\,t_j}{L+t_j}\Bigr).
```
This weight is smooth and at most $`e^{rL}`$, and $`|\nabla w_j|\le r\,w_j`$, since the derivative of $`Lt/(L+t)`$ is at most one. For $`L\to\infty`$ it increases to $`e^{r t_j}`$.

**Lemma 3.** *Let $`E\le E_N`$ and $`E<E'\le E_n`$. There are $`r>0`$ and $`C`$, and for every $`L>0`$ a number $`K`$, such that for all states $`s`$ of $`N`$ electrons*
```math
\sum_j\|w_j s\|^2\le C\|s\|^2+K\,q(s).
```

*The constant $`C`$ does not depend on $`L`$.*

*Proof.* Let $`\delta=E'-E`$ and $`r^2=\delta/4`$. Choose $`c>0`$, depending on $`L`$, so small that the functions $`f_j=c\,w_j`$ satisfy $`\sum_jf_j^2\le\tfrac12`$, and put $`a=(1-\sum_jf_j^2)^{1/2}`$. Then $`a`$ is smooth and $`a^2+\sum_jf_j^2=1`$. Since $`a\nabla a=-\sum_jf_j\nabla f_j`$ and $`\sum_jf_j^2\le a^2`$, Cauchy–Schwarz gives $`|\nabla a|^2\le\sum_j|\nabla f_j|^2`$. The product rule gives the localization formula
```math
\mathcal E(as)+\sum_j\mathcal E(f_js)=\mathcal E(s)+\tfrac12\sum_\sigma\int\Bigl(|\nabla a|^2+\sum_j|\nabla f_j|^2\Bigr)|\psi_\sigma|^2
\le\mathcal E(s)+r^2\sum_j\|f_js\|^2 .
\tag{4.1}
```
The function $`a`$ is symmetric in the electrons, so $`as`$ is a state and $`\mathcal E(as)\ge E\|as\|^2`$. Lemma 2 with $`\eta=\delta/4`$ bounds $`\mathcal E(f_js)`$ from below. On the ball $`|x_j|<R`$ the weight $`w_j`$ is at most $`B=e^{r(1+R)}`$, which does not depend on $`L`$. Since $`\|s\|^2=\|as\|^2+\sum_j\|f_js\|^2`$, (4.1) becomes
```math
\Bigl(\delta-\tfrac\delta4-r^2\Bigr)\sum_j\|f_js\|^2\le q(s)+N\,C_0\,c^2B^2\|s\|^2 ,
```
where $`C_0`$ is the constant of Lemma 2. The bracket is $`\delta/2`$. Divide by $`c^2`$. ∎

## 5. Nearly optimal states converge

**Proposition 4.** *Let $`E=E_N<E_n`$, and let $`s_k`$ be states with $`\|s_k\|=1`$ and $`q(s_k)\to0`$. A subsequence converges in $`L^2`$ to a ground state.*

*Proof.* By (1.2) the sequence is bounded in $`H^1`$, so by Lemma 1 a subsequence converges in $`L^2`$ on every ball. If $`|x|\ge NL`$, then some $`|x_j|\ge L`$, and there $`w_j^2\ge e^{rL}`$. So Lemma 3 gives
```math
\sum_\sigma\int_{|x|\ge NL}|\psi_{k,\sigma}|^2\le e^{-rL}\bigl(C+K\,q(s_k)\bigr).
```
Take $`L`$ large first and then $`k`$ large. The mass far away is small, so the subsequence converges in $`L^2`$.

The gradients converge too. The form $`q`$ is not negative, so the parallelogram identity gives $`q(s_k-s_l)\le2q(s_k)+2q(s_l)\to0`$. By (1.2) $`\|\nabla(s_k-s_l)\|\to0`$. So the limit $`t`$ is in $`H^1`$, it is antisymmetric, and $`\|t\|=1`$. By (1.2) $`q(t-s_k)\to0`$, and $`q(t)\le2q(t-s_k)+2q(s_k)`$ tends to zero. Hence $`\mathcal E(t)=E_N`$. ∎

## 6. The three statements

**Existence.** By the definition of $`E_N`$ there are normalized states with $`q(s_k)\to0`$. Proposition 4 gives a ground state.

**Finite dimension.** Suppose that for every $`d`$ there are $`d`$ orthonormal ground states. Then there is a sequence of ground states with $`\|s_k-s_l\|^2\ge\tfrac12`$ for all $`k\ne l`$. Indeed, if $`s_1,\dots,s_m`$ are found, take $`m+1`$ orthonormal ground states. Their mutual distances are $`\sqrt2`$. If each of them had a squared distance below $`\tfrac12`$ from one of $`s_1,\dots,s_m`$, two of them would be close to the same $`s_i`$, and their squared distance would be below $`2`$. So one of them can be added. By Proposition 4 a subsequence converges, which is impossible.

**Decay.** Take $`E=E_N`$ and $`E_N<E'\le E_n`$. For a ground state $`q(s)=0`$, so Lemma 3 says $`\sum_j\|w_js\|^2\le C`$ for every $`L`$, with the same $`r`$ and $`C`$ for all ground states. Let $`L\to\infty`$. By monotone convergence $`e^{r|x_j|}\psi_\sigma`$ is in $`L^2`$ for every $`j`$. Since $`|x|\le N\max_j|x_j|`$, the function $`e^{b|x|}\psi_\sigma`$ is in $`L^2`$ for $`b=r/N`$. ∎

## In Lean

| Here | Theorem | File in `lean/MolecularGround` |
| --- | --- | --- |
| (1.1), (1.2) | `State.exists_gradSq_le`, `State.exists_excess_le` | `Analysis/Minimizers.lean` |
| Lemma 1 | `localCompactness` | `Proofs/LocalCompactness.lean` |
| Lemma 2 | `exists_threshold_bound` | `Analysis/Threshold.lean` |
| Lemma 3 | `exists_tail_bound` | `Analysis/Tails.lean` |
| Proposition 4 | `exists_limit_state` | `Analysis/Minimizers.lean` |
| Statements 1 to 3 | `binding`, `exists_ground_state`, `ground_states_finite`, `ground_states_decay` | `Proofs/Binding.lean`, `MainTheorems.lean` |
