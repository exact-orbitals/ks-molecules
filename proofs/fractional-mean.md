# Kohn–Sham potentials at prescribed mean electron number

The four fixed-number statements in the [integer proof](README.md) concern one number sector of the interacting Hamiltonian. We now allow the number of electrons to vary between members of an ensemble while prescribing its mean. This introduces two separate problems: attaining the minimum at the prescribed mean, and finding a one-body potential for the resulting density. The trimer statement shows why the larger class of potentials is needed even when the prescribed mean is not an integer.

The argument has four steps. A supporting line for the integer ground energies selects the sectors of the interacting minimizer. The positivity result for strictly bound molecules then applies to each occupied nonvacuum sector; the vacuum contributes zero density. The constrained kinetic-energy minimum can be inverted at the total density. A comparison of localized energy traces proves uniqueness, without assuming finite kinetic energy of a competing ground ensemble. Finally, a stretched equilateral trimer supplies a minimizing fractional density whose inverse lies outside the three smaller classes.

Fix finitely many distinct nuclei $`R_a\in\mathbb R^3`$ of real charges $`Z_a>0`$, with $`Z=\sum_a Z_a`$. In Hartree units set

```math
 V(x)=\sum_a\frac{Z_a}{|x-R_a|},\qquad
 H_j=\sum_{i=1}^j(-\Delta_i/2-V(x_i))+\sum_{i<k}|x_i-x_k|^{-1},
 \qquad E_j=\inf\sigma(H_j),\quad E_0=0 .
```

Use open space, two spin states, no field or spin constraint, zero temperature, normal fermionic Fock states and spin-summed densities. Omit nuclear repulsion throughout. A representative is a real local spin-independent potential with a noninteracting minimizing ensemble of the given density at the same mean.

**Theorem.** Let $`N>0`$ be real and suppose there is a strictly bound integer count $`q_0\ge\lceil N\rceil`$, meaning $`E_{q_0}<E_{q_0-1}`$. The interacting minimum is attained and equals the lower convex envelope $`C`$ of the integer energies at $`N`$. Every minimizer occupies finitely many counts, each occupied $`j>0`$ satisfying $`E_j<E_{j-1}`$ even if $`j>Z`$. For every minimizing ensemble and every supplied spin-summed density $`\rho`$ of that ensemble, the density has a continuous representative positive everywhere, including the nuclei.

Each such $`\rho`$ has a ground one-body density matrix at trace $`N`$ and a stationary normal Fock representative with potential $`v\in\mathcal C_2`$, unique there almost everywhere modulo one constant. One can take a stationary countable mixture of determinants at $`\lfloor N\rfloor,\lceil N\rceil`$. Every representing minimizer has finite kinetic energy. Moreover $`v+V\in L^\infty_{\rm loc}`$ and $`v`$ is smooth off the nuclei. The closable class $`\mathcal C_2`$ requires $`v\in L^1_{\rm loc}`$ and a semibounded closable form for $`h_v=-\Delta/2+v`$ on $`C_c^\infty`$, using its closure for energies.

The strict-count hypothesis includes every $`0<N\le Z`$, because each integer $`n<Z+1`$ is strictly bound. It also admits above-neutral means, including means whose own ceiling is not strictly bound if a later count is. If there is no strict count at or above the mean, [the plateau theorem](fractional-expanded-means.md#2-the-interacting-minimum) determines the infimum and gives an exact threshold-state attainment criterion, but establishes no density representation on that plateau.

For the corresponding ground one-body density-matrix representation, this is the strongest uniform guarantee among $`\mathcal C_2`$, the absolute infinitesimal class $`\mathcal C_1`$, global Kato and Lieb, even for noninteger means alone. In $`\mathcal C_1`$, for every $`\epsilon>0`$ there is $`C_\epsilon`$ such that

```math
 \int |v||f|^2\le\epsilon\|\nabla f\|_2^2+C_\epsilon\|f\|_2^2
 \qquad (f\in H^1).
```

There exist $`D_0<\infty`$ and $`0<t_0<1`$ such that **for every** equilateral side $`D>D_0`$ and **every** $`0<t<t_0`$, three unit protons have a minimizing density

```math
 \rho=(1-t)n_3+t n_2,\qquad N=3-t,
```

with no scalar representing potential in $`\mathcal C_1`$, where representation here means a minimizing spatial one-body density matrix of trace $`3-t`$ with that density. Take $`n_3`$ from a selected real $`M_S=1/2`$ ground member even under the mirror interchanging sites 2 and 3, and $`n_2`$ from the ground singlet. For each such geometry the selected pair is fixed for the entire interval of $`t`$.

## The interacting minimum at fixed mean

The [shell trial and localization](fractional-attainment-inverse.md#which-integer-sectors-can-appear) give $`E_j\le E_{j-1}`$, strictly for $`j-1<Z`$, and an isolated ground space of finite dimension at every strict drop.

A spatial one-body matrix has trace equal to the mean and satisfies $`0\le X\le2I`$ by Pauli. One-body energies are form traces by monotone approximation after a shift. For $`\delta>0`$, $`h_{-V}`$ has finite spectral rank below $`-\delta`$. Otherwise an orthonormal sequence there is bounded in $`H^1`$ by Hardy and goes to zero locally in $`L^2`$ by compactness. Its attraction vanishes by Cauchy–Schwarz and Hardy on balls and decay of $`V`$ outside, contradicting the spectral bound. Dropping repulsion gives

```math
 0\ge E_j\ge-\delta j-2\operatorname{Tr}(h_{-V}+\delta)_- ,
 \qquad E_j/j\longrightarrow0 .
```


Over nonnegative integers take

```math
 \lambda=\min_{q\ge N}\ \max_{p<N}\frac{E_q-E_p}{q-p}.
```

The maximum is negative at the hypothesized strict count $`q_0`$: for every $`p<N`$, $`p\le q_0-1`$ and monotonicity gives $`E_p\ge E_{q_0-1}>E_{q_0}`$. The maximum tends to zero at infinity. Thus a pair $`p<N\le q`$ realizes $`\lambda<0`$. Its line $`L`$ lies below every $`E_i`$ for $`i<N`$ by maximality. For each $`j\ge N`$ some $`i<N`$ gives $`E_j\ge E_i+\lambda(j-i)\ge L(j)`$ by minimality. Thus $`C=L`$ on $`[p,q]`$; the line is a negative supporting line at $`N`$.

Write $`d_j=E_j-L(j)`$. The contacts $`d_j=0`$ are finite and for each nonzero contact

```math
 I_j=E_{j-1}-E_j=-\lambda+d_{j-1}>0 .
```

Mixing ground states at $`p,q`$ attains $`C(N)`$. Indeed dephasing in number preserves energy and density. For sector probabilities $`p_j`$ and conditional states $`\Gamma_j`$, the excess is

```math
 \sum_{p_j>0}p_j\left[d_j+\operatorname{Tr}((H_j-E_j)\Gamma_j)\right].
```

Finite mean makes the affine part integrable. Thus minimizers are exactly the states of that mean with diagonal blocks supported on contact ground spaces. Positivity excludes coherences with their kernels. Contacts may be unused. The bracketing pair suffices for attainment without imposing a two-count rule. Off the contacts $`d_j\ge c(1+j)`$ since $`d_j/j\to-\lambda`$. This prevents loss of mean at high counts along minimizing sequences. On contacts the spectral gaps force concentration on finite-dimensional ground spaces with uniformly small spatial tails.

The [expanded mean proof](fractional-expanded-means.md) gives the supporting-line argument and the distinct plateau criterion in full. The exact supporting line for the trimer, including its exposure against *every* integer sector, is derived in [fractional-trimer.md](fractional-trimer.md#exposure-against-all-counts). Its neutral and ionic ground members are selected before the mixture weight varies.

## A potential for the total density

By the [bound-sector estimates](fractional-attainment-inverse.md#physical-densities), each contributing nonvacuum ground vector has a positive Lipschitz density smooth off the nuclei. Diagonalizing gives a finite mixture with at least one such term. Add the linear estimates and take the norm of the weighted square roots to get

```math
 \rho>0,\qquad \int\rho=N,\qquad A=\sqrt\rho\in H^1,\qquad
 \Delta\rho\in L^1,\qquad \Delta\rho+4V\rho\in L^\infty .
```

Consequently $`\Delta\rho\le C_B\rho`$ on each compact ball $`B`$ by the positive minimum there.

Minimize $`T(X)=\frac12\operatorname{Tr}(-\Delta X)`$ over spatial matrices $`0\le X\le2I`$ of density $`\rho`$, with value $`T_s(\rho)`$. The [relative subgradient argument](fractional-attainment-inverse.md#the-density-constrained-inverse-at-real-trace) gives a real optimizer

```math
 X=\sum_i a_i|\phi_i\rangle\langle\phi_i|=2P+G ,
```

with filled projection $`P`$, $`PG=0`$ and $`\|G\|<2`$ by compactness. On the real algebra $`\mathcal Y`$ of locally $`H^1`$ functions with finite norm $`\|u\|_\infty+\|A\nabla u\|_2`$, $`u\mapsto T_s((1+u)\rho)`$ has a continuous subgradient $`\ell`$ at zero. Neighboring masses can vary. For

```math
 q(f,b)=\tfrac12\int\nabla f\cdot\nabla b-\ell(fb/\rho),\qquad f,b\in A\mathcal Y,
```

addition, removal and rotation give $`q(f,\phi_i)=\epsilon_i\langle f,\phi_i\rangle`$ in a suitable occupied basis, with $`\epsilon_i\le0`$ on $`P`$, zero for $`0<a_i<2`$, and $`q\ge0`$ on $`P^\perp`$.

Vary the whole unfilled part by $`m=1+tu/2`$, $`u\in\mathcal Y`$. For some $`c`$ independent of $`t`$,

```math
 \langle f,mGm f\rangle
 \le\|G\|(\|P^\perp f\|+|t|\|u\|_\infty\|f\|/2)^2
 \le2\|P^\perp f\|^2+2ct^2\|f\|^2
```

by Young's inequality. Thus $`(2P+mGm)/(1+ct^2)`$ obeys the cap for both signs. Its relative density change is $`tu\rho_G/\rho+O_{\mathcal Y}(t^2)`$ since $`\rho_G/\rho=1-\rho_{2P}/\rho`$ uses only a finite sum of squared ratios $`\phi_i/A\in\mathcal Y`$. Write

```math
 \tau=\tfrac12\sum_i a_i|\nabla\phi_i|^2,\qquad e=\sum_i a_i\epsilon_i\phi_i^2 .
```

The subgradient inequality for both signs gives

```math
 \ell(u\rho_G/\rho)=\left.\frac d{dt}T(mGm)\right|_{0}
 =\int u\tau_G+\tfrac14\int\nabla u\cdot\nabla\rho_G .
```

Indeed the product rule gives quadratic remainder $`t^2T(uGu)/4`$, finite by $`T(G)<\infty`$ and $`\int\rho_G|\nabla u|^2<\infty`$. Adding the filled equations tested with $`u\phi_i`$ and weighted by $`a_i`$ yields

```math
 \ell(u)=\int u(\tau-e)+\tfrac14\int\nabla u\cdot\nabla\rho,\qquad
 v=\frac{\Delta\rho/4-\tau+e}{\rho}.
```


Apply the [closure argument](fractional-attainment-inverse.md#the-density-constrained-inverse-at-real-trace). On compact tests $`q`$ is the form of $`h_v`$, with $`v\in L^1_{\rm loc}`$ locally bounded above. A lowest occupied orbital $`g`$ can be chosen positive and bounded below on compacts. The identity

```math
 2q(f,f)-2\epsilon_{\min}\|f\|_2^2=\|g\nabla(f/g)\|_2^2\qquad(f\in C_c^\infty\text{ real})
```

gives closability and simplicity at the bottom. Cutoff exhaustion puts $`h_v\phi_i=\epsilon_i\phi_i`$ in the closed realization. The lower bound from $`q`$ passes to the closure, so every negative level is doubly filled and remaining occupation is at zero. Hence $`X`$ minimizes the form trace even against infinite-kinetic competitors. The [local regularity deduction](fractional-attainment-inverse.md#what-follows-about-the-potential-class) uses these equations, the positive $`g`$, bounded levels and the density estimates to give the claimed regularity.

The [normal Fock trace correspondence](fractional-fock.md) applies to every valid nonnegative form shift, including infinite energies. For any capped matrix of trace $`N`$, give each spin copy of orbital $`i`$ a half-open interval of length $`a_i/2`$, laid consecutively in $`[0,N)`$. Select those hit by a uniform point of $`[0,1)`$ and its nonnegative integer translates. Each copy is selected at most once with its required marginal. The count is $`\lfloor N\rfloor`$ or $`\lceil N\rceil`$. The possible finite subsets are countable, giving a determinant mixture realizing the matrix. For $`X`$ these determinants fill all negative spin orbitals and otherwise use only zero modes. The mixture commutes with number and Hamiltonian. Its counts may differ from the interacting ones.

## Uniqueness without assuming finite kinetic energy

Let $`w\in\mathcal C_2`$ also represent $`\rho`$ by a minimizing normal Fock ensemble. By the [Fock trace correspondence](fractional-fock.md), its reduced spatial matrix $`Y`$ minimizes at trace $`N`$. The reverse realization of comparison matrices permits this reduction; the kinetic trace correspondence will return finite kinetic energy to the original ensemble. Write $`F(B)=\operatorname{Tr}(h_w B)`$. Semiboundedness and smooth compact trials give finite $`F(Y)`$. Conjugation averaging permits real $`Y`$, preserving even an infinite kinetic trace.

Use smooth cutoffs $`\chi_R=\cos\theta(x/R)`$ where $`\theta`$ is zero on the unit ball and $`\pi/2`$ outside twice that ball. Write $`B_R=\chi_R B\chi_R`$ for $`B=X,Y`$. For either form shifted to be nonnegative, the localization identity with the complementary sine gives

```math
 Q(\chi_R f)\le Q(f)+O(R^{-2})\|f\|^2
```

on the core and then by closure. Thus the upper limits of $`T(X_R),F(Y_R)`$ are at most $`T(X),F(Y)`$. For either matrix and either shifted form, lower semicontinuity and Fatou on the orbital sum bound the lower limit from below by the full trace, allowing infinity. Shifts pass to the limit since the masses converge.

Density domination bounds each occupied orbital locally. By [clipping](fractional-attainment-inverse.md#uniqueness-without-an-extra-kinetic-assumption), those of $`Y`$ are locally $`H^1`$. Indeed clipping real core approximants between smooth compact barriers $`\pm b`$ costs at most $`2Q(b)`$ by the min-max identity. Then $`\int |w|b^2<\infty`$ gives weak $`H^1`$ compactness where the barriers enclose the limit. Bounded compact $`H^1`$ functions have the integral form by bounded mollification. Both potential sums are absolutely bounded by $`\int |w|\chi_R^2\rho`$, so all terms are finite and

```math
 T(Y_R)+F(X_R)=T(X_R)+F(Y_R) .
```

Taking lower and upper limits respectively gives

```math
 T(Y)+F(X)\le T(X)+F(Y)<\infty .
```

Both reverse comparisons hold separately, by the prescribed density for $`T`$ and by the full trace $`N`$ for $`F`$. Hence $`T(Y)=T(X)`$ and $`X`$ minimizes for $`w`$. The kinetic trace identity proves finite kinetic energy of the original competing ensemble, not only of its reduced matrix.

By [spectral filling](fractional-attainment-inverse.md#uniqueness-without-an-extra-kinetic-assumption), each minimizing matrix fills the space strictly below a Fermi energy twice and has remaining occupation on that energy, even at an essential threshold. Thus the positive-occupation eigenspace of $`X`$ containing $`g`$ is finite dimensional and invariant under both operators. There $`h_w-h_v`$ acts as multiplication by $`w-v`$ by subtracting local equations, inserting a cutoff around each test support by form continuity and locality. Diagonalizing this difference shows that $`w-v`$ takes only its finitely many eigenvalues almost everywhere since $`g>0`$. Off the nuclei it agrees with the smooth quotient $`((h_w-h_v)g)/g`$, whose numerator is a finite sum of $`h_v`$ eigenfunctions. Connectedness gives one constant.

Adding $`s`$ shifts the fixed-mean energy by $`sN`$ and Fermi energies by $`s`$. At noninteger trace partial occupation pins the Fermi energy for a fixed potential. A closed shell can allow an interval. The interacting supporting slopes remain $`[C'_-(N),C'_+(N)]`$, whose width gives the derivative jump.

## Why the larger class is needed: a fractional trimer

Take any large $`D`$ and $`0<t<1`$ for which the specified mixture admits a minimizing spatial one-body density matrix of trace $`3-t`$ in a $`\mathcal C_1`$ potential. Its shifted form norm is equivalent to the $`H^1`$ norm. The same equal-density matrix comparison proved above (with $`Y`$ already a minimizing one-body matrix) gives $`v\in\mathcal C_1`$ in the zero Fermi gauge above. Reflection across $`y=0`$ swaps sites 2 and 3 and preserves $`\rho`$. The reflected potential differs by a constant, zero by reflecting twice. Average $`X`$ under reflection, preserving both minima, and use a real parity basis. The simple positive bottom is even and lies below zero since $`N>2`$. Its line is filled twice. Since $`N<3`$, all other occupation is at zero.

**A common interval of odd occupation.** For the averaged matrix write $`(\sqrt{a_i}\phi_i)_i=AU`$. Then $`|U|=1`$, the cap means $`\int\rho\,U\otimes U\le2I`$ by the Gram identity, and twice the kinetic excess over $`\frac12\|\nabla A\|_2^2`$ is $`\int\rho|\nabla U|^2`$.

Apply the [bridge comparison](fractional-trimer.md#the-occupied-odd-line). Failure to force odd occupation on a common interval would give all-even minimizers along $`D\to\infty`$, $`t\to0^+`$. In units $`De^{-D}/2`$ the doubled trial excess has upper limit at most $`4.657`$. Its cap norm is at most $`(1-t)(1.98+o(1))+2t`$, and the [uniform ion bound](fractional-trimer.md#two-scales-for-the-ion) makes the scaled ion cost $`O(t)`$. Conversely $`\rho\ge(1-t)n_3`$ bounds the neutral cap by $`2/(1-t)`$ and the neutral excess by the mixed excess divided by $`1-t`$. The two reflected site vectors coincide, forcing asymptotic orthogonality to the first by the cap. The two bridges from site 1 give a lower limit $`16/\pi>4.657`$. This fixes common $`D_0,t_0`$ after including the geometric thresholds.

An occupied odd orbital therefore restricts to a Dirichlet ground orbital on $`y>0`$ by odd extension and spectral ordering. Choose the positive sign $`h`$ there by [half-space positivity](fractional-trimer.md#the-occupied-odd-line). Occupation gives $`h\le C A`$. The potential formula before averaging and $`2\tau\ge|\nabla A|^2`$ give $`\Delta A\ge2vA`$. Hence $`\Delta h=2vh`$ implies

```math
 (\Delta+2\nabla\log A\cdot\nabla)(h/A)\le0
```

off the nuclei.

**The crossing.** Fix such $`D,t`$ now. Constants may depend on them and on the representative. Let $`r`$ be distance to the centroid, $`\omega`$ the radial direction, $`\kappa=\sqrt{2I_3}`$ and $`w_0=e^{-\kappa r}r^{1/\kappa-1}`$. For tagged fibers $`F_j=\sqrt j\,\Psi_j(x,\cdot)`$ retaining spin put

```math
 W=(\sqrt{1-t}\,F_3,\sqrt t\,F_2)/w_0,\qquad S=|W|=A/w_0 .
```

Apply the [crossing comparison](fractional-trimer.md#comparison-through-the-crossing). On a fixed angular rectangle $`(\xi,\zeta)=D(\omega_x,\omega_y)`$ inside $`y>0`$ the projection $`B`$ of $`F_3/w_0`$ onto the singlet ion with up tag is real, with $`\partial_\xi B\ge c>0`$ after choosing sign. For all large radii it has a root in $`\xi`$ with uniform interior margin over a fixed latitude interval of positive length. On a smaller rectangle still containing these roots,

```math
 S^2=(1-t)B^2+O(r^{-4}),\qquad cA\le h\le CA .
```

Indeed $`I_2>I_3`$ gives exponential smallness of $`F_2/w_0`$ by [exterior comparison](fractional-trimer.md#two-scales-for-the-ion). The ion spectator bound $`I_2-V`$ eventually exceeds $`\Delta w_0/(2w_0)`$. Thus the direct sum retains the bounds $`S\le C`$, $`|\nabla W|\ge c/r`$ and
$`\operatorname{Re}\langle W,(\Delta+2\nabla\log w_0\cdot\nabla)W\rangle\ge-CS^2/r^2`$.
These and the supersolution $`h/A`$ are the inputs to the cited comparison. Its bounded positive-part test uses only finite mass for exhaustion.

**One cutoff at the crossing scale.** Put $`a=w_0/r^2`$, $`b=a/(a+h)`$ and $`\chi=\theta b`$. Use a smooth cutoff $`\theta`$ supported on this smaller patch and $`R/2<r<3R`$, with $`|\nabla\theta|\le C/R`$. Take it equal to one for $`R<r<2R`$ around the roots over an interior latitude interval of positive length, with fixed angular margin. Since $`h\ge c w_0 |B|`$,

```math
 b\le(1+c r^2|B|)^{-1},\qquad \|\chi\|_2^2=O(R).
```

Indeed the slope gives $`\int b^2\,d\xi\le C/r^2`$ and the volume element is comparable to $`r^2\,dr\,d\xi\,d\zeta`$.

At the root $`h\le C a`$, so $`b\ge c_0>0`$. At displacement $`K/r^2`$ in $`\xi`$, $`h\ge c K a`$ by the lower slope. Fix $`K`$ so $`b\le c_0/2`$ there. Cauchy–Schwarz forces $`\int|\partial_\xi\chi|^2\,d\xi\ge c r^2`$ on the intervening interval. Since $`|\partial_\xi\chi|\le Cr|\nabla\chi|`$, integration yields

```math
 \|\nabla\chi\|_2^2\ge cR^3 .
```


Since $`h`$ is smooth and positive on the compact support, testing its zero-energy equation by $`\chi^2/h`$ gives the same ground-state identity as before,

```math
 \|h\nabla(\chi/h)\|_2^2
 =\|\nabla\chi\|_2^2+2\int v\chi^2
 \le 2\|\nabla\chi\|_2^2+C\|\chi\|_2^2
```

using $`\epsilon=1/2`$. With $`z=1-b\in[0,1]`$, differentiating $`\chi`$ gives

```math
 (1+z)\nabla\chi=b\nabla\theta+z\chi\nabla\log a+z h\nabla(\chi/h).
```

Since $`|\nabla\log a|`$ is bounded, $`\|\nabla\theta\|_2=O(\sqrt R)`$ and $`z/(1+z)\le1/2`$,

```math
 \|\nabla\chi\|_2\le C\sqrt R+\tfrac12\|h\nabla(\chi/h)\|_2
 \le C'\sqrt R+2^{-1/2}\|\nabla\chi\|_2 .
```

This contradicts the lower bound as $`R\to\infty`$.

## The smaller classes

As in the [class inclusions](fractional-potential-classes.md), Lieb $`L^{3/2}+L^\infty`$ implies $`\mathcal C_1`$ by truncation and Sobolev. Global $`K_3`$ means uniformly vanishing Newton integrals of $`|v|`$ over small balls. Thus the free resolvent kernel $`e^{-k|x-y|}/(4\pi|x-y|)`$ integrates against $`|v(y)|`$ to $`o(1)`$ uniformly in $`x`$ as $`k\to\infty`$, by splitting at a small radius and summing uniformly bounded cube masses outside. Schur's test on $`L^2(|v|\,dx)`$ bounds $`\||v|^{1/2}(-\Delta+k^2)^{-1/2}\|^2`$ by this supremum, first for bounded truncations. This gives $`\mathcal C_1`$.

Thus the uniform obstruction holds separately at each $`N\in(3-t_0,3)`$ over systems and minimizing densities. It concerns the specified mixture. The spatial partner average, other mixtures and sharpness at arbitrary other means do not follow.

The terminal argument above uses a reciprocal cutoff. The [expanded trimer proof](fractional-trimer.md#comparison-through-the-crossing) also gives the logarithmic annulus test used in the Lean verification. The physical estimates behind the crossing, including the small spectral splitting and relative tagged-fiber comparison, are proved in [fractional-trimer-estimates.md](fractional-trimer-estimates.md).
