# Attainment and the common inverse at real trace

This page supplies the analytic details used in [fractional-mean.md](fractional-mean.md). The notation and physical Hamiltonians are those of that page. The supporting-line argument there requires the strict binding and compactness estimates below, not a global ionization cutoff. The one-body inverse is constructed at the total density.

## Which integer sectors can appear?

The following details verify the classical binding and ionization inputs.
The Coulomb forms are well defined and semibounded on $`H^1`$ in each
sector by the three-dimensional Hardy inequality in one coordinate,
also with the pole at another electron, and Cauchy–Schwarz. Smooth
compact states form a core by approximation and antisymmetrization.
Sending an extra normalized electron in an expanding distant shell
beside a compact trial state gives $`E_n\le E_{n-1}`$. Disjoint supports
make antisymmetrization an orthogonal sum with no cross terms.

**Strict drops.** At $`E_n<E_{n-1}`$ the ground level is isolated and of
finite multiplicity. Indeed localize into one compact region and $`n`$
regions with $`|x_i|>R`$. For example take $`b_i=b(|x_i|/R)`$ where $`b`$ is
smooth, takes values in $`[0,1]`$, vanishes up to 1 and equals one beyond 2. Normalize the list
$`\prod_i(1-b_i), b_1,\dots,b_n`$ by its Euclidean norm. The denominator
is bounded below for fixed $`n`$, and gradients are $`O_n(1/R)`$. The first
cutoff preserves antisymmetry and the $`i`$th outer one preserves it among
the other electrons. Squaring gradients gives the localization error
$`O_n(R^{-2})`$. On each outer term drop the $`i`$th kinetic energy and
its repulsions, leaving the lower bound $`E_{n-1}-O(1/R)`$. Thus a normalized
minimizing sequence is tight, since its total outer mass times
$`E_{n-1}-E_n-O(1/R)`$ is at most its energy excess plus $`O_n(R^{-2})`$.
The form bound on attraction gives a bounded $`H^1`$ norm. Local compactness
then yields strong $`L^2`$ compactness and attainment by form lower
semicontinuity. An absent gap or infinite multiplicity would give an
orthonormal minimizing sequence by spectral projection.

In particular every integer $`1\le n<Z+1`$ gives a strict drop. Induct from
vacuum. Cut the preceding normalized ground state off with all radii
below $`\delta R`$, equal to one below $`\delta R/2`$ in every coordinate.
The energy cost after normalization is $`O_\delta(R^{-2})`$ by the eigenstate
identity for a cutoff, with error $`\tfrac12\int|\nabla\chi|^2|\Psi|^2`$
before normalization. Put the new electron in a scaled smooth shell
$`R<|x|<(1+\delta)R`$. In addition to $`O_\delta(R^{-2})`$ the cost is
at most

```math
 \frac{n-1}{(1-\delta)R}
 -\frac{Z}{(1+\delta)R+\max_a|R_a|}.
```

Choose $`\delta>0`$ small first and then $`R`$ large. This verifies the
binding range used in the [strict-binding positivity result](positivity.md).

## Physical densities

First suppose the occupied nonempty sectors are finite in number and
strictly bound, as proved for every positive mean with a strictly bound count at or above its ceiling in [fractional-expanded-means.md](fractional-expanded-means.md). Each ground space is finite
dimensional, so each conditional ground density is a finite mixture.
The [strict-binding positivity theorem](positivity.md)
gives positivity at every finite point, including nuclei, for every such
spin-summed vector density. Because $`N>0`$, at least one contributes with
positive weight. The [density estimates](density-regular.md)
apply separately at each occupied integer. Thus

```math
 \rho>0,\quad \int\rho=N,\quad \sqrt\rho\in H^1,\quad
 \Delta\rho\in L^1,\quad \Delta\rho+4V\rho\in L^\infty.
```

The square-root gradient bound follows by taking the Euclidean norm
of the vector of weighted square roots. All other displayed regularity
bounds add linearly. The density is Lipschitz, smooth off the
nuclei and exponentially decaying with constants for the fixed finite
mixture. On a compact set $`D`$ the essential upper bound on $`\Delta\rho`$
and $`\min_D\rho>0`$ give $`\Delta\rho\le C_D\rho`$. These are precisely
the local hypotheses used below. No conclusion about an individual
threshold component of a plateau minimizer is made here.

## The density-constrained inverse at real trace

We adapt the [fixed-number construction](kinetic-energy.md) to a variable mass.
The target constraint stays exact. Let neighboring densities vary also
in *mass*. This sets the Fermi energy to zero, allows one-sided variations
of each occupation, and permits a quadratic correction of the occupation
cap even in infinite rank.

Let $`\rho`$ be any continuous strictly positive density of finite real
mass $`N>0`$, with $`\sqrt\rho\in H^1`$, $`\Delta\rho\in L^1_{\rm loc}`$ and
$`\Delta\rho\le C_D\rho`$ on compacts $`D`$. We first prove existence and
uniqueness under these hypotheses. Define

```math
 T_s(\sigma)=\inf_{\rho_\gamma=\sigma}
 \tfrac12\operatorname{Tr}(-\Delta\gamma)
```

over positive trace-class spatial matrices $`\gamma\le2`$ of finite
kinetic energy $`T(\gamma)`$. Necessarily $`\operatorname{Tr}\gamma=\int\sigma`$.
Complex conjugation averaging preserves the kinetic energy, order and
density, so real matrices suffice in constructing the inverse.

**Minimizer and relative subgradient.** Put

```math
 Y=\{u\in L^\infty\cap H^1_{\rm loc}\mid\sqrt\rho\,\nabla u\in L^2\},
 \qquad \|u\|_Y=\|u\|_\infty+\|\sqrt\rho\,\nabla u\|_2 .
```

This real normed algebra contains constants. The extended function
$`u\mapsto T_s((1+u)\rho)`$ is convex by mixing matrices and bounded above
on the half-unit ball. In fact for $`\sigma=(1+u)\rho`$ there,
$`\|\nabla\sqrt\sigma\|_2`$ is uniformly bounded by the product rule.
The slab construction
uses the sum of rank-one matrices of
$`\cos(\pi(Lx_1-k)/2)\sqrt\sigma`$ restricted to $`|Lx_1-k|\le1`$ for
$`k\in\mathbb Z`$. The squared cosines sum to one, giving trace
$`\int\sigma`$, density $`\sigma`$ and kinetic energy
$`\tfrac12\|\nabla\sqrt\sigma\|_2^2+\pi^2L^2\int\sigma/8`$.
The norm is at most twice the largest slab mass by separating odd and
even indices. Since $`\sigma\le3\rho/2`$, a common large $`L`$ gives norm
below two by absolute continuity of the one-dimensional marginal.
Separation of the convex epigraph at zero gives a continuous real
subgradient $`\ell`$ on $`Y`$. In particular

```math
 T(\gamma)-T_s(\rho)\ \ge\ \ell(\rho_\gamma/\rho-1) \tag{2}
```

whenever this relative change belongs to $`Y`$.

There is a real minimizer $`\gamma_0`$ at $`\rho`$. Extract a weak-star trace-class limit of
$`(1-\Delta)^{1/2}\gamma_k(1-\Delta)^{1/2}`$ for a minimizing sequence.
Conjugate the limit by $`(1-\Delta)^{-1/2}`$. Rank-one tests give the
order bounds, finite-rank tests give lower semicontinuity of the kinetic
trace, and local compactness of $`a(1-\Delta)^{-1/2}`$ for bounded
compactly supported $`a`$ preserves the density. Its integral recovers
the full trace.

**Orbital equations.** Write
$`\gamma_0=\sum_i n_i|\phi_i\rangle\langle\phi_i|=2P+G`$, listing only
positive occupations. Here $`P`$ projects onto $`F=\ker(\gamma_0-2)`$,
$`\dim F\le N/2`$, $`PG=0`$ and $`d=2-\|G\|>0`$ by compactness.
Put $`\mathcal D=\sqrt\rho\,Y\subset H^1`$. Since $`\rho`$ is locally bounded above and away from zero, the Sobolev
product and chain rules put bounded compactly supported $`H^1`$ functions
in $`\mathcal D`$. The occupied $`\phi_i`$ belong too, since
$`n_i\phi_i^2\le\rho`$ and
$`\sqrt\rho\,\nabla(\phi_i/\sqrt\rho)=\nabla\phi_i-(\phi_i/\sqrt\rho)\nabla\sqrt\rho`$.
On $`\mathcal D`$ set

```math
 q(a,b)=\tfrac12\int\nabla a\cdot\nabla b-\ell(ab/\rho).
```

Finite-rank variations with factors in $`\mathcal D`$ are tested by
(2), so the corresponding change evaluated with $`q`$ is nonnegative.

Adding a small multiple of a rank-one projection in $`F^\perp`$ gives
$`q\ge0`$ there on $`\mathcal D`$. Removing a sufficiently small multiple from an occupied orbital
gives $`q(\phi_i,\phi_i)\le0`$, likewise on all of $`F`$. In particular
each partially occupied orbital is a null vector of the restricted
nonnegative form on $`\mathcal D\cap F^\perp`$.

For unit vectors $`\phi\in F`$ and $`\psi\in\mathcal D\cap F^\perp`$, replace
$`d|\phi\rangle\langle\phi|`$ in $`\gamma_0`$ by the projection with the
same coefficient on $`\cos t\,\phi+\sin t\,\psi`$. The remainder is
nonnegative and at most $`2-d`$ on $`\mathbb R\phi\oplus F^\perp`$,
with the other filled orbitals unaffected. Thus both signs of $`t`$
are allowed, giving $`q(\phi,\psi)=0`$. Diagonalizing $`q`$ on $`F`$ now yields

```math
 q(a,\phi_i)=\epsilon_i\langle a,\phi_i\rangle,\qquad
 \epsilon_i\le0,\qquad \epsilon_i=0\ \text{if }n_i<2,
 \qquad q(a,a)\ge\sum_{i\in F}\epsilon_i|\langle a,\phi_i\rangle|^2 .
 \tag{3}
```

Here $`i\in F`$ indexes the chosen basis of $`F`$. If $`F`$ is empty only
the nonnegative form and its null vectors are needed.

**Obtaining a function in infinite rank.** Write
$`\tau=\tfrac12\sum_i n_i|\nabla\phi_i|^2`$,
$`e=\sum_i n_i\epsilon_i\phi_i^2`$, and use subscripts $`G`$ for the
unfilled part. For fixed $`u\in Y`$ set $`m_t=\sqrt{1+tu}`$ and consider

```math
 \gamma_t=2(1-Ct^2)P+m_tGm_t .
```

For small $`|t|`$, the second term has $`P,P^\perp`$ blocks with norms
at most $`A t^2`$, $`A|t|`$, $`2-d/2`$ on the first diagonal, off diagonal
and second diagonal respectively. This follows from $`PG=0`$ and
$`\|m_t-1\|_\infty=O(|t|)`$. Choosing
$`2C\ge A+2A^2/d`$ gives $`\gamma_t\le2`$ by completing the square,
and positivity holds for small $`t`$. The relative density change is
$`t u\rho_G/\rho-Ct^2\rho_{2P}/\rho\in Y`$ since $`\rho_G=\rho-\rho_{2P}`$.
The product rule gives

```math
 T(m_tGm_t)=T(G)+t\int u\tau_G+\tfrac t4\int\nabla u\cdot\nabla\rho_G
 +\tfrac{t^2}8\int\frac{\rho_G|\nabla u|^2}{1+tu}.
```

All sums converge by finite kinetic energy and
$`\sum_{i\notin F} n_i|\phi_i||\nabla\phi_i|\le\sqrt{\rho_G}\sqrt{2\tau_G}`$.
Both signs in (2) therefore determine
$`\ell(u\rho_G/\rho)`$ by the linear coefficient. Add the finitely many
equations (3) tested with $`u\phi_i`$ and weighted by $`n_i`$ on $`F`$ to get

```math
 \ell(u)=\int u(\tau-e)+\tfrac14\int\nabla u\cdot\nabla\rho,\qquad
 v=\frac{\Delta\rho/4-\tau+e}{\rho}. \tag{4}
```

No limit of a sequence of values of $`\ell`$ on orbital sums is required.
On compactly supported $`u\in Y`$, bounded mollification and dominated
convergence give $`\ell(u)=-\int u v\rho`$. Thus $`v\in L^1_{\rm loc}`$,
$`v\le C_D/4`$ locally, and $`q`$ agrees with the ordinary potential form
when one factor is compactly supported. For the physical densities
$`v\rho\in L^1`$ by (4).

**Closure and spectrum.** The lower bound in (3) gives closure and the spectrum directly. For clarity, the lowest occupied
energy $`\epsilon_*`$ exists since there are at most $`\dim F+1`$ levels.
It minimizes the Rayleigh quotient on $`\mathcal D`$ by (3). Taking the
absolute value of a real minimizing orbital preserves the form and
gives a nonnegative weak eigenfunction $`g`$. On any ball it satisfies
$`-\Delta g+c g\ge0`$ for some $`c\ge0`$ by the local upper bound for $`v`$.
Weak Harnack and connectedness give positive essential infimum on
compacts. The original orbital divided by $`g`$ is then locally $`H^1`$
and takes only the values $`\pm1`$, hence is constant. Take $`g`$ itself
as that orbital.

Testing its equation with $`\zeta^2/g`$ for real $`\zeta\in C_c^\infty`$
gives

```math
 q_v(\zeta)-\epsilon_*\|\zeta\|_2^2
 =\tfrac12\|g\nabla(\zeta/g)\|_2^2 .
```

This proves closability. If $`\zeta_k\to0`$ in $`L^2`$ and the weighted
gradients are Cauchy, their limit vanishes locally by division by $`g`$
and closedness of the weak gradient, hence globally. The same identity
extends to the form domain and gives simplicity at $`\epsilon_*`$.
Bounded compactly supported $`H^1`$ functions are in the closure by
bounded mollification against $`|v|`$. For smooth compact cutoffs $`\chi`$,
(3) with $`\chi^2\phi_i`$ yields

```math
 \bar q_v(\chi\phi_i)=\epsilon_i\|\chi\phi_i\|_2^2
                  +\tfrac12\int|\nabla\chi|^2\phi_i^2. \tag{5}
```

Apply this to differences of expanding cutoffs. It gives form convergence
to $`\phi_i`$, and testing against the smooth core yields
$`h_v\phi_i=\epsilon_i\phi_i`$ for the operator of the closed form.
The lower bound in (3) passes by form density, also on complex functions
by splitting real and imaginary parts. Thus $`h_v`$ has precisely the
negative eigenvalues listed, fully occupied, and is nonnegative on
$`F^\perp`$. For any positive trace-class $`\gamma\le2`$, at **any** finite
mass, summing the bound gives

```math
 \operatorname{Tr}(h_v\gamma)\ \ge\
 2\sum_{i\in F}\epsilon_i
 =\operatorname{Tr}(h_v\gamma_0). \tag{6}
```

Form traces here and below are taken after a constant shift to a
nonnegative operator and may be $`+\infty`$. This includes competitors
with infinite kinetic energy. The argument works for every real kinetic
minimizer with the same $`\ell`$. Formula (4) then identifies the same
$`v`$ by compact tests.

## From occupations to a stationary ensemble

Every Fock state of finite mean has a positive spin-summed one-body
matrix bounded by two under the Pauli principle. The trace is the mean,
and the expectation of the sum of the one-body Hamiltonians is its
form trace by monotone approximation after a shift. Conversely take
any such matrix of trace $`N`$. List each spatial eigenvector of positive
occupation twice, once per spin, with weights $`n_i/2\le1`$. Lay these
half-open intervals consecutively in $`[0,N)`$. For $`U`$ uniform on
$`[0,1)`$ take all intervals containing a point $`U+j`$ for integers $`j\ge0`$.
An interval is selected with probability its length, at most once.
There are $`\lfloor N\rfloor`$ or $`\lceil N\rceil`$ selected intervals,
the latter with probability $`N-\lfloor N\rfloor`$ when $`N`$ is noninteger.
Their finite subsets are countable. The corresponding determinant
mixture realizes the matrix, including its kinetic and form traces.

Apply this construction to $`\gamma_0`$. Every determinant fills all
negative spin orbitals and uses only zero modes in addition. By (6)
it minimizes also at its own particle number, and is an eigenstate.
The mixture commutes with both number and Hamiltonian. A nonintegral
trace forces a partially occupied level, necessarily at zero in this
gauge. Neither isolation nor finite multiplicity of that level is needed.
Nothing forces the auxiliary determinants to use the interacting support.
Conversely the same realization shows that minimization at fixed mean
over Fock states and over one-body matrices are equivalent.

## Uniqueness without an extra kinetic assumption

Let $`w\in\mathcal C_2`$ have a minimizing ensemble with density $`\rho`$
at the same mean. Take the real part of its spin-summed matrix $`\gamma'`$,
preserving the energy and density. Conjugation also preserves the possibly
infinite kinetic trace.

**Filling for a competitor.** Let $`r(t)=\operatorname{rank}1_{(-\infty,t)}(h_w)`$ and
$`\mu=\sup\{t\mid 2r(t)\le N\}`$. This is finite by semiboundedness and
infinite dimension. Monotone spectral convergence gives $`2r(\mu)\le N`$.
For any matrix of mass $`M`$ the energy is at least
$`\mu M-2\operatorname{Tr}(h_w-\mu)_-`$, by separating positive and
negative parts. At $`M=N`$ this value is approachable by filling below
$`\mu`$ and spreading the remaining real trace with cap two on finitely
many vectors in $`1_{[\mu,\mu+\eta)}(h_w)`$ for each $`\eta>0`$.
There is enough dimension by definition of $`\mu`$. Equality forces

```math
 \gamma'=2\,1_{(-\infty,\mu)}(h_w)+D,\qquad
 0\le D\le2,\qquad \operatorname{ran}D\subset\ker(h_w-\mu).
 \tag{7}
```

Indeed both the hole trace on the negative part and the occupied
positive-part trace vanish. This describes *all* minimizing matrices,
also for $`h_v`$. We can therefore take real occupied eigenvectors
$`\psi_i`$ for $`\gamma'`$ with occupations $`a_i>0`$ and levels $`\eta_i`$
between $`\inf\sigma(h_w)`$ and $`\mu`$. In particular these levels are
bounded, and $`a_i\psi_i^2\le\rho`$.

**Local Sobolev control by clipping.** Every real locally bounded member
$`u`$ of the closed form domain of $`h_w`$ belongs to $`H^1_{\rm loc}`$.
Shift the form to a nonnegative form $`Q`$. On real bounded compactly
supported $`H^1`$ functions the integral formula holds by bounded
mollification as above. Hence

```math
 Q(y\wedge z)+Q(y\vee z)=Q(y)+Q(z)
```

by the Sobolev gradient rule. Take smooth real core approximants $`u_k`$
in form norm. For a compact set choose $`b=M\theta`$ with $`\theta\ge0`$
smooth compact, equal to one near that set, and $`M`$ a bound for $`|u|`$
there. Then $`z_k=(u_k\wedge b)\vee(-b)`$ satisfies
$`Q(z_k)\le Q(u_k)+2Q(b)`$. As $`|z_k|\le b`$ and $`w`$ is locally
integrable, this bounds $`\|\nabla z_k\|_2`$. The $`L^2`$ limit agrees
locally with $`u`$, proving the claim by weak compactness.

Thus every $`\psi_i`$ is locally $`H^1`$. Its equation on bounded compactly
supported $`H^1`$ tests is the ordinary weak equation. In detail, smooth
cutoff multiplication is bounded in form norm by the two-cutoff
localization identity applied after scaling a cutoff to have modulus
at most $`1/2`$, with complementary cutoff $`\sqrt{1-\chi^2}`$.
A factor equal to one near the test support may therefore be inserted
on $`\psi_i`$ by core approximation and locality. Both factors are now
bounded compactly supported $`H^1`$.

Apply (5) for $`w`$ and sum with weights $`a_i`$. This gives, for each
smooth compact cutoff $`\chi`$,

```math
 T(\chi\gamma'\chi)+\int w\chi^2\rho
  =\int\chi^2\sum_i a_i\eta_i\psi_i^2
    +\tfrac12\int |\nabla\chi|^2\rho. \tag{8}
```

Absolute convergence of the potential sum follows from
$`\int|w|\chi^2\rho<\infty`$, and the right side is finite. Test the
lower bound $`h_w\ge c=\inf\sigma(h_w)`$ on $`\chi\sqrt\rho`$ to bound
the same potential term from below. Taking cutoffs $`\chi_R`$ equal to
one on $`B_R`$, bounded by one with gradients $`O(R^{-1})`$, yields

```math
 T(\gamma')\le
 \tfrac12\|\nabla\sqrt\rho\|_2^2+\operatorname{Tr}(h_w\gamma')-cN
 <\infty .
```

Here lower semicontinuity follows by first counting the gradients on
any fixed ball. The global bound $`\sqrt\rho\in H^1`$, the finite minimizing energy $`\operatorname{Tr}(h_w\gamma')`$, and semiboundedness make the displayed upper bound finite.

**Comparison at equal density.** For any finite-kinetic $`0\le\gamma\le 2`$
of density $`\rho`$, its cut-down $`\chi_R\gamma\chi_R`$ has energy
$`T(\chi_R\gamma\chi_R)+\int w\chi_R^2\rho`$ by the same compact-support
argument. Its mass tends to $`N`$, so the affine lower bound preceding
(7) has limit $`\operatorname{Tr}(h_w\gamma')`$. Subtract (8), whose
right side has that limit too. Both kinetic terms converge by the product
rule and the gradient bound on the cutoff. Thus $`T(\gamma)\ge T(\gamma')`$.
In particular $`\gamma'`$ minimizes the constrained kinetic energy, hence
also represents $`\rho`$ for $`v`$ by the common-subgradient construction.
No global pairing with $`w`$ has been assumed.

**One constant.** Every positive occupation eigenspace of $`\gamma'`$
is finite dimensional and invariant under both operators by (7).
The simple positive ground orbital $`g`$ of $`h_v`$ belongs to one such
space $`L`$. Indeed every minimizing matrix fills the bottom or is
supported there if the Fermi energy is the bottom. Subtract the two
local equations on $`L`$. Multiplication by $`w-v`$ acts there as the
symmetric matrix $`(h_w-h_v)|_L`$. In a basis diagonalizing this matrix
each basis function vanishes off the set where $`w-v`$ equals its
eigenvalue. Since $`g>0`$ almost everywhere, $`w-v`$ takes only finitely
many values almost everywhere. It is locally $`H^1`$, being the quotient
of $`(h_w-h_v)g\in L`$ by $`g`$ with positive local lower bounds. A
finite-valued Sobolev function has zero gradient almost everywhere by
the gradient rule on level sets. Connectedness gives a single constant.

Adding a constant $`s`$ adds $`sN`$ to every fixed-mean energy and shifts
all one-body levels and permissible Fermi energies by $`s`$. At noninteger
mean a partially filled level pins the Fermi energy for a given potential.
At a closed shell a gap may allow an interval. These shifts do not
change the [interacting supporting slope set](fractional-mean.md#the-interacting-minimum-at-fixed-mean). A jump in that slope is the
difference of the two convex-envelope derivatives, which need not be
given by adjacent integer energies.

## What follows about the potential class?

We now return to the physical ground densities in the [Physical densities](#physical-densities) section, rather than merely the earlier abstract existence and uniqueness hypotheses. Their positivity and local Lipschitz control, bounded Coulomb remainder $`\Delta\rho+4V\rho`$, and smoothness off the nuclei are the additional inputs to [potential-regular.md](potential-regular.md), sections 1–6. The local orbital equations, positive locally bounded-below lowest orbital, bounded occupied levels, density domination and (4) give its weighted unit-vector equation and strict form inequality. These depend on the finite set of doubly filled orbitals and not on integrality of the trace; take the Fermi energy to be zero. The local Lipschitz bound for $`\rho`$ controls the difference quotients; the difference quotient and Hardy estimates give bounded local gradients. The bounded Coulomb remainder then controls $`v+V`$, and the smoothness of $`\rho`$ off the nuclei allows repeated differentiation.
For the physical densities this gives $`\tau\in L^\infty_{\rm loc}`$,
$`v+V\in L^\infty_{\rm loc}`$ by the bounded Coulomb remainder above,
and smoothness off the nuclei. Thus $`v\in K_{3,\rm loc}`$ and
$`v\in L^p_{\rm loc}`$ for $`1\le p<3`$.

For the stationary normal ensemble and the exact energy and gradient correspondence with arbitrary original Fock vectors, see [fractional-fock.md](fractional-fock.md).

## In Lean

The attainment root is `physical_real_mean_attainment`; the normal representation root is `normal_fock_physical_representation_verified`. Both are wrapped in [Solution.lean](../lean/Solution.lean). The fixed-sector positivity and potential regularity arguments are included in the [integer proof](README.md). The real-trace matrix and normal-Fock bridges are mapped on [fractional-fock.md](fractional-fock.md).
