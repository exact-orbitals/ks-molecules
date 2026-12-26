# Statement

## Setting

**The molecule.** Take finitely many nuclei at distinct fixed points $`R_a\in\mathbb R^3`$ with real charges $`Z_a>0`$, and $`N\ge1`$ electrons with spin. In atomic units the attraction of the nuclei and the energy operator of the electrons are
```math
V(y)=\sum_a\frac{Z_a}{|y-R_a|},\qquad H_N=-\tfrac12\Delta-\sum_jV(x_j)+\sum_{j<k}\frac1{|x_j-x_k|} .
```
A wave function has one component for each choice of the $`N`$ spins, is antisymmetric, and lies in $`H^1`$. Let $`E_N`$ be the infimum of the energy over all normalized wave functions, and $`E_0=0`$. A *ground state* is a normalized wave function with the energy $`E_N`$.

**Strict binding** means $`E_N<E_{N-1}`$: it costs energy to remove an electron.

**The density.** A mixed ground state $`\sum_kw_k|\Psi_k\rangle\langle\Psi_k|`$ has ground states $`\Psi_k`$ and weights $`w_k\ge0`$ of sum one. With a single weight it is pure. Its *density* is the function $`\rho`$ on $`\mathbb R^3`$ whose integral over every region is the expected number of electrons there.

**The class of potentials.** The class $`\mathcal C_2`$ consists of the real locally integrable functions $`v`$ on $`\mathbb R^3`$ for which the form
```math
q_v(f)=\tfrac12\int|\nabla f|^2+\int v\,|f|^2
```
on smooth functions with compact support is bounded below and closable in $`L^2(\mathbb R^3)`$. The closure of this form belongs to a self-adjoint operator $`H_v=-\frac12\Delta+v`$.

**Noninteracting electrons.** A *density matrix* of $`N`$ electrons is $`\gamma=\sum_in_i|\varphi_i\rangle\langle\varphi_i|`$ with orthonormal complex orbitals $`\varphi_i`$ and occupations $`0\le n_i\le2`$ of sum $`N`$. It has the density $`\sum_in_i|\varphi_i|^2`$, the kinetic energy $`\frac12\sum_in_i\int|\nabla\varphi_i|^2`$, and the energy $`\operatorname{Tr}H_v\gamma=\sum_in_iq_v(\varphi_i)`$ with the closed form. The energy is infinite if an orbital with $`n_i\ne0`$ is not in the domain of the closed form, or if the sum diverges.

A potential $`v\in\mathcal C_2`$ *represents* $`\rho`$ if some density matrix has the least energy $`\operatorname{Tr}H_v\gamma`$ of all density matrices of $`N`$ electrons, the density $`\rho`$, and finite kinetic energy.

## The four statements

Let $`E_N<E_{N-1}`$.

1. **Existence.** The molecule has a ground state with $`N`$ electrons.
2. **Finite dimension.** The ground states span a space of finite dimension.
3. **Exponential decay.** There is a number $`b>0`$ with $`e^{b|x|}\Psi\in L^2`$ for every ground state $`\Psi`$, where $`x=(x_1,\dots,x_N)`$.
4. **Kohn–Sham potential.** Let $`\rho`$ be the density of a ground state, pure or mixed.
   - (a) After a change on a null set $`\rho`$ is continuous, and $`\rho(y)>0`$ for every $`y\in\mathbb R^3`$.
   - (b) Some $`v\in\mathcal C_2`$ represents $`\rho`$.
   - (c) The function $`v+V`$ is essentially bounded on every compact set, and $`v`$ is smooth off the nuclei.
   - (d) If $`v'\in\mathcal C_2`$ also represents $`\rho`$, then $`v'=v+c`$ almost everywhere with a real constant $`c`$.

In the language of density functional theory, statement 4 says that the ground-state density of a strictly bound molecule is noninteracting ensemble *v*-representable. Statements 1 to 3 are known, and the Lean project proves them again.

[SCOPE.md](SCOPE.md) sets each statement beside its Lean theorem and says what is not claimed.
