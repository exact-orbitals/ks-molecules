# Attainment at any strictly bound real mean and the energy plateau

The two extra fractional theorems extend the interacting part of [the real-mean proof](fractional-mean.md). The notation is the same: $`E_n`$ is the infimum in the $`n`$-electron sector, $`E_0=0`$, and $`C`$ the lower convex envelope. A count $`n\ge1`$ is strictly bound if $`E_n<E_{n-1}`$. The mean $`N`$ need not be an integer.

The decisive condition is that some integer $`q\ge\lceil N\rceil`$ is strictly bound, not necessarily the ceiling itself. This covers every positive mean through neutrality and above it as far as a strict count is available. Under this condition every minimizer occupies finitely many sectors, and every occupied nonvacuum sector is strictly bound. Apply [the physical density estimates](fractional-attainment-inverse.md#physical-densities) to the nonvacuum support and the same inverse and stationary representation arguments, which use the trace $`N`$ but not the inequality $`N\le Z`$. There is no additional inverse hypothesis above neutrality.

When no such strict count exists, the result is limited to the energy infimum and attainment. In particular the theorem does not establish positivity or scalar representation of threshold-state densities.

## 1. The integer energies

**Lemma 1.** (a) $`E_n\le E_{n-1}`$ for $`n\ge1`$, with strict inequality if $`n<Z+1`$. (b) $`E_n/n\to0`$. (c) Every strictly bound count has a ground state.

*Proof.* (c) is [statement 1 of the integer theorem](ground-states.md#6-the-three-statements).

(a) Let $`\Phi`$ be a normalized state of $`n-1`$ electrons, supported where all $`|x_i|<R`$, with $`R>0`$ enclosing every nucleus. Put electron $`n`$ into $`g_R(x)=R^{-3/2}g(x/R)`$, where $`g`$ is smooth, radial and normalized with support in $`1<|x|<2`$, and antisymmetrize. The terms have disjoint supports. By Newton's theorem every charge inside the shell sees the same potential, so

```math
 E_n\le\langle\Phi,H_{n-1}\Phi\rangle+\frac{c_1}{R^2}-(Z-n+1)\frac{c_2}R,\qquad
 c_1=\tfrac12\|\nabla g\|_2^2,\quad c_2=\int\frac{g^2}{|x|}>0. \tag{1}
```

Fix $`\Phi`$ with compact support and energy close to $`E_{n-1}`$, and let $`R\to\infty`$. This gives $`E_n\le E_{n-1}`$. For the strict inequality use induction on $`n<Z+1`$. The state with $`n-1`$ electrons and the energy $`E_{n-1}`$ exists: it is the vacuum or, by the induction hypothesis and (c), a ground state $`\Psi`$. Take $`\Phi=\chi\Psi/\|\chi\Psi\|`$ with a symmetric cutoff $`\chi`$ that is one where all $`|x_i|<R/2`$, zero unless all $`|x_i|<R`$, and has $`|\nabla\chi|\le c/R`$. The eigenvalue equation gives $`\langle\chi\Psi,(H_{n-1}-E_{n-1})\chi\Psi\rangle=\frac12\int|\nabla\chi|^2|\Psi|^2`$, so $`\Phi`$ has the energy $`E_{n-1}+O(R^{-2})`$. In (1) the term of order $`1/R`$ is negative and wins for large $`R`$.

(b) If there are no nuclei, the nonnegative kinetic and repulsive energies can be made arbitrarily small by scaling and separation, so all $`E_n=0`$. Otherwise let there be $`M`$ nuclei. Then $`-\tfrac12\Delta-V=\frac1M\sum_a\bigl(-\tfrac12\Delta-\frac{MZ_a}{|x-R_a|}\bigr)`$, a mean of hydrogen operators. The $`k`$-th shell of the operator with charge $`MZ_a`$ has $`2k^2`$ spin orbitals of energy $`-(MZ_a)^2/(2k^2)`$, so a full shell contributes $`-(MZ_a)^2`$. The first $`K`$ shells hold at least $`2K^3/3`$ electrons. Drop the repulsion and use Pauli's principle:

```math
 0\ge E_n\ge-M\sum_aZ_a^2\,\bigl\lceil(3n/2)^{1/3}\bigr\rceil .\qquad\square
```


## 2. The interacting minimum

**The supporting line.** Let $`q_0\ge N`$ be strictly bound. For integers $`q\ge N`$ put

```math
 s(q)=\max_{0\le p<N}\frac{E_q-E_p}{q-p}.
```

Every $`p<N`$ satisfies $`p\le q_0-1`$, so $`E_p\ge E_{q_0-1}>E_{q_0}`$ and $`s(q_0)<0`$. By Lemma 1(b) $`s(q)\to0`$. So $`s`$ has a least value $`\lambda<0`$. Let $`q`$ and $`p`$ attain it, and let $`L`$ be the line of slope $`\lambda`$ through $`(p,E_p)`$ and $`(q,E_q)`$.

The line lies below all energies. For $`i<N`$ this is $`\frac{E_q-E_i}{q-i}\le\lambda`$. For $`j\ge N`$ some $`i<N`$ has $`\frac{E_j-E_i}{j-i}=s(j)\ge\lambda`$, so $`E_j\ge E_i+\lambda(j-i)\ge L(j)`$. Since $`L`$ touches the energies at $`p<N\le q`$, $`C(N)=L(N)`$.

Put $`d_n=E_n-L(n)\ge0`$, and call $`n`$ a *contact* if $`d_n=0`$. There are finitely many contacts, because $`d_n/n\to-\lambda>0`$. Every contact $`n\ge1`$ is strictly bound:

```math
 E_{n-1}-E_n=-\lambda+d_{n-1}>0 .
```


**The minimizers.** The mean and the energy of an ensemble depend only on the probabilities $`\pi_n`$ of the counts and on the normalized states $`\Gamma_n`$ of $`n`$ electrons for $`\pi_n>0`$. If the mean is $`N`$, then $`\sum_n\pi_nL(n)=L(N)`$, and the energy is

```math
 L(N)+\sum_{\pi_n>0}\pi_n\bigl(d_n+\operatorname{Tr}((H_n-E_n)\Gamma_n)\bigr). \tag{2}
```

Every summand of the excess above $`L(N)`$ is nonnegative. The contacts $`p`$ and $`q`$ have ground states (or the vacuum), and their mixture with mean $`N`$ has the energy $`L(N)`$. So the minimum is attained and equals $`C(N)`$. By (2) the minimizers are exactly the ensembles of mean $`N`$ whose occupied counts are contacts with all $`\Gamma_n`$ in the ground space. This proves part 1. $`\square`$

**The plateau.** Suppose that no integer $`q\ge N`$ is strictly bound, and put $`E_*=\inf_nE_n`$. By Lemma 1(a) $`E_n=E_*`$ for all $`n\ge\lceil N\rceil-1`$. Let $`J`$ be the least count with $`E_J=E_*`$. Then $`J<N`$. If $`J>0`$, it is strictly bound by minimality and has a ground state; if $`J=0`$, use the vacuum. Every ensemble has at least the energy $`E_*`$. Let $`n\ge N`$. Mixtures with mean $`N`$ of the ground state at $`J`$ and of states with $`n`$ electrons and energies tending to $`E_n=E_*`$ show that the infimum is $`E_*`$. The same mixtures of integer energy values show $`C(N)\le E_*`$, and the constant minorant $`E_*`$ gives equality. If $`n`$ has a ground state, one such mixture attains it. Conversely, a minimizer at mean $`N`$ occupies some count $`n\ge N`$, and its energy is $`E_*`$ only if its states of $`n`$ electrons are ground states. No such count is strictly bound. $`\square`$

## In Lean

The configured theorems are `MolecularGround.Fractional.physicalRealMeanOfStrictCount` and `MolecularGround.Fractional.physicalRealMeanPlateau`, in [ExpandedMeanSolution.lean](../lean/MolecularGround/Fractional/ExpandedMeanSolution.lean). The first applies `physical_real_mean_of_strictCount` and returns both `PhysicalAttainment` and the original `NormalFockStationaryTarget` for every supplied minimizing density. The plateau applies `physical_real_mean_plateau` and gives the two infimum equalities, an existence equivalence, and an occupied threshold-sector witness for every minimizer. The corresponding two statements are in [Challenge.lean](../lean/Challenge.lean).
