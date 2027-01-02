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
on smooth functions with compact support is bounded below and closable in $`L^2(\mathbb R^3)`$. The integer preprint denotes this same class by $`\mathcal C`$; here we retain $`\mathcal C_2`$ to distinguish it from the narrower classes below. The closure of this form defines a self-adjoint operator $`H_v=-\frac12\Delta+v`$.

**Noninteracting electrons.** A *density matrix* of $`N`$ electrons is $`\gamma=\sum_in_i|\varphi_i\rangle\langle\varphi_i|`$ with orthonormal complex orbitals $`\varphi_i`$ and occupations $`0\le n_i\le2`$ of sum $`N`$. It has the density $`\sum_in_i|\varphi_i|^2`$, the kinetic energy $`\frac12\sum_in_i\int|\nabla\varphi_i|^2`$, and the energy $`\operatorname{Tr}H_v\gamma=\sum_in_iq_v(\varphi_i)`$ with the closed form. The energy is infinite if an orbital with $`n_i\ne0`$ is not in the domain of the closed form, or if the sum diverges.

A potential $`v\in\mathcal C_2`$ *represents* $`\rho`$ if some density matrix has the least energy $`\operatorname{Tr}H_v\gamma`$ of all density matrices of $`N`$ electrons, the density $`\rho`$, and finite kinetic energy.

## The four strictly bound statements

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

## Positive regular densities (Theorem 2 of the integer preprint)

For a fixed finite nuclear configuration and integer $`N\ge 1`$, let $`\rho`$ be everywhere positive, integrable of mass $`N`$, locally Lipschitz, smooth away from the nuclei, with $`\sqrt{\rho}\in H^1`$. Assume its distributional Laplacian is represented by a locally integrable function $`g`$ such that $`g+4V\rho`$ is locally essentially bounded. Then some $`v\in\mathcal C_2`$ represents $`\rho`$ at trace $`N`$, the function $`v+V`$ is locally essentially bounded, $`v`$ is smooth away from the nuclei, and every other representing potential in the class equals $`v`$ plus a constant almost everywhere. This statement has no interacting ground-state or strict binding hypothesis. It is the potential-construction half of statement 4.

See [the preprint, Theorem 2](https://hexagonmath.org/2701.01021v1).

## Electron numbers specified by their mean

The four strictly bound statements continue to apply to a fixed integer sector. The five statements below concern a different variational problem: the mean electron number is fixed, and the individual states in an ensemble may occupy different numbers of electrons.

Let $`Z=\sum_a Z_a`$ be the total nuclear charge and let $`N`$ now be a positive real number. Statements 1–2 concern $`N\le Z`$; statements 4–5 give the more general division according to strict binding. A normal fermionic Fock ensemble is a countable mixture of normalized vectors in the direct sum of the antisymmetric integer number spaces, including the vacuum. Its block weight $`p_n`$ is the probability of finding $`n`$ electrons, and its mean is $`\sum_n n p_n=N`$. If it has a spin-summed density, that density integrates to $`N`$. Its interacting energy is the trace of the number-sector Coulomb forms; the definition uses a common nonnegative form shift per electron to treat infinite energies without subtracting infinities.

1. **Attainment at real mean up to neutrality.** If $`0<N\le Z`$, the interacting energy has a minimum over all normal Fock ensembles of mean $`N`$. It equals the lower convex envelope of the integer ground energies $`E_n`$, including $`E_0=0`$. Every minimizing ensemble has finite occupied number support, and any occupied nonzero number sector is strictly bound and carried by its ground space. No convexity of the successive integer energies is assumed.
2. **Kohn–Sham representation at real mean up to neutrality.** If $`0<N\le Z`$, let $`\rho`$ be a spin-summed density of any minimizing ensemble. It has an everywhere positive continuous representative. There exists a real scalar potential $`v\in\mathcal C_2`$ and a noninteracting ground one-body density matrix of trace $`N`$ with that density. There is also a normal stationary determinant ensemble with the same density and mean, finite kinetic energy, and least noninteracting energy among all normal Fock ensembles of mean $`N`$. Its occupied orbital occupations lie between zero and two, and the number sectors of this determinant ensemble have counts $`\lfloor N\rfloor`$ or $`\lceil N\rceil`$. In a gauge with partially occupied eigenvalues at zero, each occupied orbital is an eigenvector. The stationary determinant mixture minimizes for every valid nonnegative form shift of $`v`$. The potential is smooth off the nuclei, $`v+V`$ is locally essentially bounded, and any closable-class potential reproducing the same density by a normal Fock ground ensemble at mean $`N`$ differs from $`v`$ by a constant almost everywhere. Such a competing ensemble also has finite kinetic energy.
3. **Sharp uniform trimer obstruction.** There are $`D_0`$ and $`0<t_0<1`$ such that for every equilateral geometry of three unit-charge nuclei at separation $`D>D_0`$, a pair of actual interacting ground states can be selected, a real mirror-even neutral three-electron ground member with $`M_S=1/2`$ and a two-electron ground singlet. Write their densities as $`\rho_3`$ and $`\rho_2`$. The *same* selected pair works for every $`0<t<t_0`$. Their mixture with weights $`1-t`$ and $`t`$ is a minimizing normal Fock ensemble at mean $`3-t`$, with density

   ```math
   \rho_t=(1-t)\rho_3+t\rho_2.
   ```

   Every scalar representing potential for $`\rho_t`$ at trace $`3-t`$ is outside all three classes: the absolute infinitesimally form-bounded class $`\mathcal C_1`$, the global Kato class $`K_3`$, and the Lieb class $`L^{3/2}+L^\infty`$. Here representation is by a ground one-body density matrix at that trace. The first two statements supply the physical state and its representation in $`\mathcal C_2`$; the exclusion does not assert that every fractional density fails these smaller classes.

4. **Attainment and representation beyond neutrality when a strict drop is available.** Let $`N>0`$ and assume there is an integer $`r\ge\lceil N\rceil`$ with $`E_r<E_{r-1}`$. Then the entire attainment conclusion of statement 1 and the stationary representation conclusion of statement 2 hold at $`N`$. In particular, all occupied nonvacuum sectors of every minimizing ensemble are strictly bound, and every supplied minimizing spin-summed density has the stated scalar representation.

5. **The plateau of integer energies.** Let $`N>0`$ and assume there is no integer $`q\ge\lceil N\rceil`$ with $`E_q<E_{q-1}`$. The lower convex envelope at $`N`$ and the infimum of the finite energies of normal Fock ensembles of mean $`N`$ both equal $`\inf_{n\ge0} E_n`$. The infimum is attained if and only if at least one integer count $`n\ge\lceil N\rceil`$ has an actual normalized ground state. Moreover, every minimizing ensemble has at least one such count with positive block weight and $`E_n=E_{n-1}`$, for which an actual normalized sector ground state exists. This last statement does not establish positivity or Kohn–Sham representation for the threshold densities.

See [SCOPE.md](SCOPE.md#fractional-mean-statements) for the exact propositions and assumptions of the Lean challenge.
