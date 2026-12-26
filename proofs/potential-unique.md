# The potential represents the density, and it is unique

Let $`\rho`$, $`\gamma`$, $`\varphi_i`$, $`\varepsilon_i`$, $`\mu`$ and $`v`$ be as in [orbital-equations.md](orbital-equations.md). By [potential-regular.md](potential-regular.md) $`v+V`$ is bounded on compact sets, all occupied orbitals are continuous, and one of them, $`\varphi_*`$, has no zero.

For a real locally integrable function $`w`$ let $`q_w(f)=\frac12\int|\nabla f|^2+\int w f^2`$ for test functions $`f`$. The class $`\mathcal C_2`$ consists of the $`w`$ for which this form is bounded below and closable in $`L^2`$. Its closure is again denoted by $`q_w`$. The energy of a density matrix $`\sum_kp_k|a_k\rangle\langle a_k|`$ in $`w`$ is $`\sum_kp_kq_w(a_k)`$, and it is infinite if some occupied $`a_k`$ is not in the domain. A *ground state* in $`w`$ is a density matrix of $`N`$ electrons with the least energy.

> **Theorem.** 1. $`v`$ is in $`\mathcal C_2`$, and $`\gamma`$ is a ground state in $`v`$.
>
> 2. Let $`v'\in\mathcal C_2`$ have a ground state $`\gamma'`$ with the density $`\rho`$ and finite kinetic energy. Then $`v'-v`$ is constant almost everywhere.
>
> Both statements hold also for density matrices with complex orbitals.

## 1. The class

By (2) of [orbital-equations.md](orbital-equations.md) the form $`q_v`$ is bounded below on test functions. For a test function $`b`$ the function $`vb`$ is in $`L^2`$, since $`(v+V)b`$ is bounded with compact support, and by Hardy's inequality $`Vb\in L^2`$. Add a constant $`s`$ to $`v`$, so that $`q_{v+s}(f)\ge\|f\|^2`$. Let the test functions $`f_k`$ be a Cauchy sequence for this form with $`f_k\to0`$ in $`L^2`$. The bilinear form of $`f_k`$ and a test function $`b`$ is $`\int f_k(-\frac12\Delta b+(v+s)b)`$, which tends to zero. So the limit of $`f_k`$ in the completion is orthogonal to all test functions, and it is zero. Hence $`v\in\mathcal C_2`$.

**Bounded functions with compact support.** For every $`w\in\mathcal C_2`$ a bounded function $`f\in H^1`$ with compact support is in the domain, and $`q_w(f)`$ is given by the integral. For the averages of $`f`$ over small balls with a smooth density are test functions with a common bound and a common compact support, they converge in $`H^1`$, and their integrals against $`w`$ converge.

## 2. A ground state

Let $`\chi_k`$ be cutoffs with $`0\le\chi_k\le1`$, equal to one on the ball of radius $`k`$, with $`|\nabla\chi_k|\le C/k`$. For an occupied orbital $`\varphi`$ with the energy $`\varepsilon`$ and a cutoff $`\chi`$ the equation (1) of [orbital-equations.md](orbital-equations.md) with $`a=\chi^2\varphi`$ gives
```math
q_v(\chi\varphi)=\varepsilon\|\chi\varphi\|^2+\tfrac12\int|\nabla\chi|^2\varphi^2 .
```
The same holds for $`\chi=\chi_j-\chi_k`$. So $`\chi_k\varphi`$ is a Cauchy sequence for the form. Hence $`\varphi`$ is in the domain, and $`q_v(\varphi)=\varepsilon`$. The energy of $`\gamma`$ is $`\sum_in_i\varepsilon_i=\mu N+2\sum_{i\in F}(\varepsilon_i-\mu)`$.

The lower bound (2) of that page passes to the closed form. Let $`\eta=\sum_kp_k|a_k\rangle\langle a_k|`$ be any density matrix of $`N`$ electrons with finite energy. The sum of the lower bounds for $`a_k`$ with the weights $`p_k`$ is
```math
\sum_kp_k\,q_v(a_k)\ge\mu N+\sum_{i\in F}(\varepsilon_i-\mu)\langle\varphi_i,\eta\varphi_i\rangle .
```
As $`\langle\varphi_i,\eta\varphi_i\rangle\le2`$ and $`\varepsilon_i\le\mu`$, the right side is at least the energy of $`\gamma`$. This proves the first statement.

## 3. One ground state for both potentials

**Lemma.** *Let $`\eta`$ and $`\eta'`$ be density matrices with the continuous density $`\rho`$ and the finite kinetic energies $`T`$ and $`T'`$. If $`\eta'`$ has the energy $`E'`$ in $`w\in\mathcal C_2`$, then $`\eta`$ has in $`w`$ an energy of at most $`E'+T-T'`$.*

The integral $`\int w\rho`$ need not exist. So we compare the energies after a cutoff.

*Proof.* Let $`s`$ be a constant with $`q_{w+s}(f)\ge\|f\|^2`$. Take functions $`\theta_k`$ such that $`\cos\theta_k`$ has compact support, $`\theta_k=0`$ on the ball of radius $`k`$, and $`|\nabla\theta_k|^2\le B_k\to0`$. On test functions
```math
q_{w+s}(\cos\theta_k\,f)+q_{w+s}(\sin\theta_k\,f)=q_{w+s}(f)+\tfrac12\int|\nabla\theta_k|^2f^2 .
```
So $`q_{w+s}(\cos\theta_k\,f)\le q_{w+s}(f)+\frac12B_k\|f\|^2`$, and this passes to the domain of the closed form. Sum it over the orbitals of $`\eta'`$: the energy of the cut orbitals of $`\eta'`$ in $`w+s`$ is at most $`E'+sN+\frac12B_kN`$.

An occupied orbital of $`\eta`$ or $`\eta'`$ is bounded by a multiple of $`\sqrt\rho`$, hence bounded on compact sets. So the forms of the cut orbitals are given by integrals. The part with the potential is $`\int(w+s)\cos^2\theta_k\,\rho`$ for both matrices. The kinetic energies of the cut orbitals tend to $`T`$ and $`T'`$. So the energy of the cut orbitals of $`\eta`$ is at most $`E'+sN+T-T'+o(1)`$. The cut orbitals converge to the orbitals in $`L^2`$, and the closed form is lower semicontinuous. So the orbitals of $`\eta`$ are in the domain, and the energy of $`\eta`$ in $`w+s`$ is at most $`E'+sN+T-T'`$. $`\square`$

Let $`E`$ and $`E'`$ be the least energies in $`v`$ and $`v'`$, and $`T`$ and $`T'`$ the kinetic energies of $`\gamma`$ and $`\gamma'`$. By the lemma the energy of $`\gamma`$ in $`v'`$ is at most $`E'+T-T'`$, and the energy of $`\gamma'`$ in $`v`$ is at most $`E+T'-T`$. The first is at least $`E'`$, the second at least $`E`$. So $`T=T'`$, and $`\gamma`$ is a ground state in $`v'`$ too.

## 4. A finite block of orbitals

Let $`I`$ consist of $`F`$ and the index of $`\varphi_*`$. A change of finite rank of $`\gamma`$ with vectors in the domain of $`q_{v'}`$ gives a density matrix with orbitals in this domain, as in section 1 of [orbital-equations.md](orbital-equations.md), with the form domain in place of $`H^1`$. It does not lower the energy in $`v'`$. So the lemma there applies to $`q_{v'}`$. It shows that the span of the $`\varphi_i`$, $`i\in I`$, is invariant: with a constant matrix $`M'`$
```math
q_{v'}(a,\varphi_i)=\sum_{j\in I}M'_{ij}\int a\,\varphi_j
```
for all $`a`$ in the domain. For a test function $`a`$ the left side is $`\frac12\int\nabla a\cdot\nabla\varphi_i+\int v'a\varphi_i`$. To see this, let $`\chi`$ be a cutoff that is one near the support of $`a`$. Then $`q_{v'}(a,(1-\chi)\varphi_i)=0`$, because $`(1-\chi)\varphi_i`$ is a weak limit in the form domain of test functions whose supports do not meet that of $`a`$. The bound for this is the cutoff inequality of section 3. And $`\chi\varphi_i`$ is bounded with compact support, so section 1 applies to it. In $`v`$ the equation (1) of that page holds. Subtract the two:
```math
(v'-v)\,\varphi_i=\sum_{j\in I}M_{ij}\,\varphi_j\quad\text{almost everywhere},\qquad M_{ij}=M'_{ij}-\varepsilon_i\delta_{ij}.
```

## 5. The difference is constant

The vector $`(\varphi_i(x))_{i\in I}`$ is not zero, since $`\varphi_*(x)\ne0`$. So for almost every $`x`$ the number $`v'(x)-v(x)`$ is one of the finitely many eigenvalues of $`M`$. On the other hand $`v'-v`$ agrees almost everywhere with the continuous function $`\frac1{\varphi_*}\sum_jM_{*j}\varphi_j`$. A continuous function on $`\mathbb R^3`$ with values almost everywhere in a finite set is constant. This proves the second statement.

## 6. Complex orbitals

A density matrix with real orbitals is one with complex orbitals. Conversely let $`\eta=\sum_kp_k|a_k\rangle\langle a_k|`$ have complex orbitals. Its real part is
```math
\sum_k\Big(|\sqrt{p_k}\operatorname{Re}a_k\rangle\langle\sqrt{p_k}\operatorname{Re}a_k|+|\sqrt{p_k}\operatorname{Im}a_k\rangle\langle\sqrt{p_k}\operatorname{Im}a_k|\Big) .
```
By Bessel's inequality it lies between zero and two. It has the trace and the density of $`\eta`$. For a real potential $`w`$ we have $`q_w(a)=q_w(\operatorname{Re}a)+q_w(\operatorname{Im}a)`$, so the vectors above are in the domain, and the sum of the values of $`q_w`$ is the energy of $`\eta`$. The argument with $`J\Theta J^*`$ in section 1 of [orbital-equations.md](orbital-equations.md) gives a density matrix with real orbitals and the same energy, and with finite kinetic energy if that of $`\eta`$ is finite. So the least energies, the class $`\mathcal C_2`$ and the represented densities are the same for real and for complex orbitals. $`\square`$

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Analysis/RealFormSpace`, `RegularClosability`, `CompactForms` |
| §2 | `Proofs/OrbitalEquationsGiveGround` |
| §3 | `Analysis/CosineCutoffs`, `FormLimits`, `CommonGround` |
| §4 | `Analysis/FormChange`, `GroundBlock` |
| §5 | `Proofs/PotentialUnique` |
| §6 | `Proofs/RealParts`, `RealMatricesSuffice` |

The statements are `OrbitalEquationsGiveGround`, `PotentialUnique` and `RealMatricesSuffice` in `Statements/Potential.lean`.
