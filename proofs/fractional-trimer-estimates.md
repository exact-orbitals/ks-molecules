# Ground members, tagged tails and bridge energy of the equilateral trimer

This page establishes the physical estimates used by [the fractional trimer proof](fractional-trimer.md). All nuclei here are unit protons at equilateral spacing. We use the electronic energies, omitting nuclear repulsion, and retain all spin components in the tagged fibers. Only the unperturbed equilateral geometry is needed.

## A. The low levels and the physical ground members

The splitting is exponentially small, so it cannot be determined by subtracting the polynomial localization errors. We compare a three-cycle matrix element at two times instead.

Work first without electron statistics. Put $`L=\sqrt D`$. Cut hydrogen 1s orbitals off smoothly between $`L/2`$ and $`L`$, with the cutoff the inner member of a smooth quadratic partition. Normalize. Let $`J`$ embed the six ordered products on distinct centers. For three electrons the product compression is $`E_*=-3/2-3/D+O(e^{-cL})`$, for the two-electron ion $`-1-3/D+O(e^{-cL})`$. Indeed the spherically symmetric disjoint charges give the exact remote monopoles. The norm residual is $`O(D^{-2})`$ by Taylor's inequality with the first absolute moments in $`L^2`$, plus cutoff errors.

There is a fixed gap on the product complement. In the product partition of unity, an exterior electron loses $`1/2-O(1/L)`$ against its atomic baseline. With distinct labels the localized vector is orthogonal to the full atomic product since its cutoff overlap vanishes. Excitation costs $`3/8`$. With a repeated label retain the repulsion of one repeated pair and drop the rest. Two centered hydrogen excitation forms plus their repulsion have strictly positive infimum. Otherwise a normalized minimizing sequence converges up to phase to the product ground line by the atomic gap, contradicting even the repulsion truncated at one. Remote attractions and partition errors are $`O(1/D+1/L^2)`$ on interior labels. Thus the min-max principle and the Schur complement give precisely six low levels counted with multiplicity, $`E_*+O(D^{-4})`$. For their projection $`P`$, $`(1-P)J=O(D^{-2})`$ in the graph norm by spectral separation. Hardy and interpolation give uniform equivalence with $`H^2`$ for these translated Coulomb terms.

For the neutral the assignments are bijections from electron labels to sites. Spatial triangle actions multiply on the left and electron permutations on the right. Projection followed by polar normalization intertwines both. Thus the joint low blocks are trivial times trivial, sign times sign and standard times standard, once each. Write their energies as $`E_s,E_s+a,E_s+b`$, respectively. Positivity improvement gives the trivial bottom. With $`M(u)=J^*e^{-u(H-E_s)}J`$, the three scalar block values are

```math
 m_i(u)=A_i e^{-u\Delta_i}+O(e^{-cu}),\quad
 A_i=1+O(D^{-4}),\qquad \Delta_i=0,a,b.
```

The matrix entry from the identity to a given three-cycle is $`(m_s+m_a-2m_b)/6`$, by the standard character $`-1`$ there.

Choose $`u=MD`$, fixed $`M`$ large enough for $`cM>4`$. At both $`u,2u`$ this entry is at most $`e^{-3D+O_M(\sqrt D)}`$ in absolute value. For each moving electron choose a bounded 1-Lipschitz function constant on the three radius-$`2L`$ balls, rising $`D-4L`$ from source to target (give the third the source value and extend by distance). Sum them to $`B`$. Localize again with transitions inside these plateaus. Inside, the hydrogen lower bound applies, outside, the gradient loss is at most $`1/2`$ and attractions cost $`O(1/L)`$. Dropping repulsions gives $`H-E_s-|\nabla B|^2/2\ge-C/L`$. Differentiating the squared norm under conjugation by $`e^B`$ bounds its semigroup norm by $`e^{Cu/L}`$. This bound includes same-site configurations.

To lower bound $`a`$, let $`h>0`$ be the normalized trivial state and $`k`$ the normalized real alternating state. For the heat kernel $`K_D`$ at time $`D`$ shifted by $`E_s`$, expanding the square gives

```math
 1-e^{-Da}=\tfrac12\int h(X)K_D(X,Y)h(Y)
       |k(X)/h(X)-k(Y)/h(Y)|^2\,dX\,dY.
```

Use two fixed translated product boxes interchanged by a transposition, away from the nuclei and collisions, with identical spectator box. On them $`h`$ has a uniform positive lower bound and the two quotient ranges are separated. Indeed the low-vector $`L^2`$ approximation has equal coefficients up to the alternating sign and smooth interior elliptic estimates on slightly larger collision-free boxes upgrade it uniformly.

Here is a lower estimate allowing subexponential losses. Confine the spectator to its radius-$`L`$ hydrogen ball. Its integrated Dirichlet kernel between identical boxes is at least $`c e^{D(1/2-O(e^{-cL}))}`$ by the first eigenprojection and the cutoff variational bound, which also gives nonzero box overlap by the atomic gap. Discard all other attractions. The two free endpoint kernels cost $`D^{-3}e^{-D+O(1)}`$. At bridge time $`s`$, the relative moving displacement is Gaussian of variance $`2s(1-s/D)`$ per coordinate and mean of length at least $`|D-2s|-O(1)`$. Its mean inverse radius is bounded by both the inverse mean length and a constant times inverse standard deviation, by the radial shell formula. Integrate the first bound off the central interval of width $`2\sqrt D`$, the second inside. This costs $`O(\log D)`$. Each moving path has mean distance of order $`D`$ from every allowed spectator position along the entire straight segment, costing $`O(1)`$ after integration. Jensen conditional on the spectator path and Feynman–Kac give a further factor at least $`D^{-C}`$. The shift contributes $`e^{-3D/2+O(1)}`$. Hence $`a\ge D^{-C}e^{-2D}`$ after changing $`C`$.

Subtract the two three-cycle identities. The trivial coefficient cancels exactly, giving

```math
 A_a e^{-ua}(1-e^{-ua})-2A_b e^{-ub}(1-e^{-ub})
       =O(e^{-3D+O_M(\sqrt D)}+e^{-cu}).
```

Since $`u(a+b)=O(D^{-3})`$, the first term is $`(1+o(1))ua`$ and dominates the error. Thus $`2b/a\to1`$. A quartet has symmetric spin and requires alternating space. The spin standard copy at fixed $`M_S=1/2`$ pairs with the spatial electron-standard copy to give the sign once, leaving one site-standard pair, below the quartet. The trivial spatial block cannot combine with three two-valued spins to give the sign. This checks the physical assignment directly. For the ion only its unique positive spatial ground, with singlet spin, is needed.

## B. Relative comparison up to a finite sphere

An unweighted error can exceed the signal on a bridge. We first need a relative comparison up to the finite sphere $`R_*=D^{3/2}`$.

Take $`R_1=(D/\sqrt3,0,0)`$, sites 2 and 3 reflected in $`y=0`$, with site 2 at positive $`y`$. Put $`I=E_2-E_3=1/2+O(D^{-4})`$, $`\kappa=\sqrt{2I}`$, $`p=1/\kappa-1`$, $`r_i=|x-R_i|`$, $`d=\min r_i`$, $`S_i=e^{-\kappa r_i}r_i^p`$, $`S=\sum S_i`$. For the tagged fiber $`F=\sqrt3\,\Psi(x,\cdot)`$ retaining all spins, $`n=\|F\|^2`$. It solves

```math
 \mathscr H F=0,\quad \mathscr H=-\Delta_x/2+I+H_2-E_2
                    -\sum_i1/r_i+W_x,\quad W_x=\sum_{j=1}^2|x-y_j|^{-1}.
```

Use ordered-site creation in increasing site order. In the one-down basis the even and odd vectors have coefficients $`q_e=(0,1,-1)/\sqrt2`$, $`q_o=(2,-1,-1)/\sqrt6`$, respectively, because reordering sites contributes the permutation sign. Their tagged trial fibers are $`\sum_i S_i u_i/\sqrt\pi`$, with $`u_i`$ the normalized remaining spin and spectator product after removal at site $`i`$, including the tag spin and the deletion sign. Different vacancies are orthogonal. Call the trial $`F_0`$. The graph estimate in A and $`H_x^2(L^2_{\rm rest})\hookrightarrow C_x^0(L^2_{\rm rest})`$ give absolute error $`O(D^{-2})`$ from the *cutoff* hydrogen tagged fiber. At $`d=\log D`$ replacing that fiber by $`F_0`$ adds $`o(D^{-2})`$, since $`p,\kappa-1=O(D^{-4})`$ and other sites are exponentially suppressed.

For $`d\ge\log D`$, the full spectator form including $`I`$ is at least $`I-1/d-C/d^2`$. To check this, first use the ordered ion products of A and their polar images in its exact cluster. Each image has bounded first $`L^2`$ moment about its assigned centers. Inside $`\max|y_j|\le 4D`$ the error costs $`O(D)O(D^{-2})`$. Outside, for a low ion eigenfunction $`\phi`$, localizing one electron beyond distance $`s`$ from every center loses a fixed energy against the ion since the remaining one-particle bottom is $`-1/2-o(1)`$. The cutoff identity bounds the squared tail at $`2s`$ by $`C/s^2`$ times the squared tail at $`s`$. Iteration gives arbitrary powers, uniformly. The same identity and Hardy give these powers for localized gradients. This works separately in each ordered coordinate and for all six low vectors.

Replace each repulsion from below by $`\min(1/d,1/|x-y|)`$, globally $`d^{-2}`$-Lipschitz in $`y`$. On a low basis vector its sum differs in norm from the two occupied monopoles by $`O(d^{-2})`$. Thus cancellation leaves the vacant attraction, with low-to-high leakage $`O(d^{-2})`$. The cluster complement has a fixed gap and loses at most $`3/d`$. Completing the square proves the stated form on the whole space, hence on the physical spin restriction.

For the *uncut interaction* on $`F_0`$, split each spectator at half its center-to-tag distance. The near term uses the first moment and the other uses translated Hardy on the cut tail with exponential atomic gradients. The residual is bounded by $`C(d^{-2}+D^{-2})S`$, including the trial ionic residual and $`-p(p+1)S_i/(2r_i^2)`$. The distributional norm inequality, obtained by differentiating $`(\|f\|^2+\epsilon^2)^{1/2}`$ and passing to the limit, gives the scalar comparison for $`F-F_0`$ with the above form lower bound.

For clarity, write $`L_d=-\Delta/2+I-1/d-C/d^2`$. Its action on $`g(r_i)S_i`$, divided by $`S_i`$, is

```math
 -g''/2+(\kappa-(p+1)/r_i)g'
 +(1/r_i-1/d-C/d^2-p(p+1)/(2r_i^2))g.
```

The weighted moments $`\sum_i(1+r_i-d)^k S_i\le C_k S`$ pay the adverse shift by $`|1/r_i-1/d|\le(r_i-d)/d^2`$. For $`g=2/\log D-1/r_i+r_i/D^2`$ the nearest derivative alone pays $`c(d^{-2}+D^{-2})S`$, since the adverse sum is at most $`C S[(\log D)^{-1}+(d+1)/D^2]/d^2`$. A fixed multiple dominates the inner error. The positive-part test is in $`H^1_0`$ on this exterior since both competitors are in $`H^1`$ and the inner trace is ordered. The scalar zeroth order coefficient is positive there. No outer quotient data enter. Consequently

```math
 \|F-F_0\|\le C(1/\log D+D^{-1/2})S,\qquad
 d\ge\log D,\quad |x|\le R_* .
```

On compact inner site balls up to $`\log D`$ the absolute error already suffices. This comparison covers the occupation bridges and a sphere for both symmetry members. No inverse of a splitting within the ion cluster entered.

## C. Propagation to the exterior and the transverse zero

Continue with the unperturbed equilateral molecule and its own normalized, positive spatial ion ground $`\phi`$. The latter is isolated and simple. The ground ion projection includes the up tag spin in the chosen total spin projection. The other tag spin cannot couple to the singlet. On $`r=R_*`$, put $`b=\langle\phi,F\rangle`$ and $`\epsilon_D=1/\log D+D^{-1/2}`$. Section B yields

```math
 \|F\|\le CS,\qquad |b-b_*|\le C\epsilon_D S,\qquad
 b_*=\sum_i c_i S_i.
```

Indeed the positive symmetric ion is within $`O(D^{-2})`$ of the equal normalized sum of singlet vacancy products by A and positivity. Singlet contraction of the other two spins, including the alternating deletion sign, gives cyclic differences of $`q`$ divided by $`\sqrt{6\pi}`$ up to overall sign. Hence $`c_e`$ is a fixed nonzero multiple of $`(1,-1/2,-1/2)`$ and $`c_o`$ of $`(0,1,-1)`$.

For $`r\ge R_*`$, the screened nuclear field differs from $`-3/r`$ by $`O(D/r^2)`$. Also

```math
 \|(W_x-2/r)\phi\|\le CD/r^2 .
```

The cutoff argument in B now starts outside $`2D`$, with a uniform fixed energy loss for the remote spectator by the one-electron lower bound. More explicitly a coordinate cutoff vanishing inside $`r/4`$ and one beyond $`r/2`$ gives the recursive tail estimate at those radii. At $`r\ge D^{3/2}`$ any fixed number of dyadic steps is available for large $`D`$, giving any needed inverse powers there, including for localized gradients. Inside $`4D`$ the first moment costs $`O(D)`$. For the moment outside $`4D`$, dyadic shells and the first cutoff bound $`C/s^2`$ on squared mass, iterated twice beyond $`8D`$, suffice. Translated Hardy on the tail treats the moving singularity.

For a full-space lower form use the positive clipped repulsion of B with ceiling $`2/r`$, now on the entire low ion cluster. Its norm error from $`2/r`$ on that cluster is $`O(D/r^2)`$ by the same moments, including all spin copies. The high gap remains fixed. This gives $`I-1/r-CD/r^2`$ after completing the square. Thus one needs no upper operator bound on the unprojected repulsion. The norm comparison gives $`\|F\|\le CS`$ everywhere outside $`R_*`$. Here and below the supersolution for the scalar bound is

```math
 S\,g(r),\qquad g=A+B D(1/R_*-1/r).
```

Indeed $`\Delta g=0`$, and the positive cross term divided by $`S_i`$ is
$`BD r^{-2}(\kappa-p/r_i)\nabla r\cdot\nabla r_i\ge cBD/r^2`$.
Adverse errors cost $`CDg/r^2`$. Choose $`A`$ for the boundary and $`B`$ large, then $`D`$ large. Since $`D/R_*\to0`$ the comparison closes. This also applies to an inhomogeneous source $`CD S/r^2`$.

Project onto the actual ion ground. Its ionic energy cancels exactly. The moment bound and full upper comparison give

```math
 |(-\Delta/2+I-1/r)(b-b_*)|\le CD S/r^2 .
```

The shifted hydrogen weights contribute only the same error. Taking $`A=C\epsilon_D`$ in the inhomogeneous barrier gives $`|b-b_*|\le C\epsilon_D S`$ out to infinity. All comparisons use exterior $`H^1`$ tests as in B.

**Angular error test.** Put $`w=e^{-\kappa r}r^p,\ Y=D^2/r`$ and use the sphere of radius $`D`$ for angular distances. On bounded polar charts $`\zeta=D(\omega_x,\omega_y)`$, $`\omega_z>0,\ 0<Y\le1`$, $`S/w`$ is bounded. Dividing the last scalar equation by $`w`$ and multiplying by $`-2r^2/D^2`$ gives for $`E=(b-b_*)/w`$

```math
 |E|\le C\epsilon_D,\qquad
 |\mathcal A E|\le C/D,\qquad
 \mathcal A=(Y^2/D^2)\partial_{YY}+
 (2\kappa-2pY/D^2)\partial_Y+\Delta_{\mathbb S_D^2}.
```

The removed zeroth order term is $`p(p+1)E/D^2`$. We verify a reflected-difference estimate locally. Given two close angular points reflect across their geodesic bisector. In the positive half of a unit ball about their midpoint let $`s`$ be distance to the bisector and $`\rho`$ distance to the midpoint. Both reflected charts lie inside a larger fixed cap. For $`Y_0\le1/2`$ dominate both signs of the reflected difference by

```math
 A(s-s^2/2)+K[\rho^2+4(Y-Y_0)^2]+\eta/Y .
```

Here $`\Delta s\le0`$, $`\Delta\rho^2\le4`$, and $`\mathcal A(1/Y)\le0`$ for large $`D`$. Take $`K=2\|E\|_\infty`$, $`A`$ a sufficiently large multiple of $`K+C/D`$. The barrier pays the difference source, vanishes or is nonnegative on the mirror and dominates on the lateral and $`Y=1`$ boundaries. Truncate near zero before sending $`\eta`$ to zero. At the two points $`s=\rho`$ is half their distance. Hence the Lipschitz error is $`O(\epsilon_D)`$, with no assumed derivative at $`Y=0`$. Interior scalar regularity follows also from the locally bounded right side.

By Taylor expansion including one $`\zeta`$ derivative,

```math
 S_i/w=e^{-\kappa Y/6}\exp(\kappa (R_i/D)_{xy}\cdot\zeta)
        (1+O(D^{-2})).
```

The common factor cannot be discarded at $`r\sim D^2`$. The even reference up to a fixed factor is
$`e^{\kappa\zeta_x/\sqrt3}-e^{-\kappa\zeta_x/(2\sqrt3)}\cosh(\kappa\zeta_y/2)`$.
Take a small fixed rectangle around the simple root at $`\zeta_y=1,\ \kappa=1`$ with the two vertical sides of opposite sign. The $`x`$ derivative stays bounded below after choosing the sign. The odd reference there contains $`\sinh(\kappa\zeta_y/2)`$ and stays away from zero on a smaller such rectangle. Thus for all $`r\ge2D^2`$ there is a unique transverse even zero for every latitude in the rectangle, strictly inside $`y>0`$. Only the even branch is needed below.

**The other channels.** Fix the molecule now. Let $`Q`$ remove the actual singlet ground. Its ionic gap $`\delta>0`$ may be tiny. For $`r`$ sufficiently large the $`Q`$ diagonal is bounded below by $`I+\delta/2`$ using repulsion positivity. Its source is bounded by $`C_D w/r^2`$ from $`QW_x\phi\,b`$. The norm inequality and a constant times $`w/r^2`$, whose scalar residual has leading factor $`\delta/2`$, give $`\|QF\|\le C_D w/r^2`$ after matching an inner sphere. Subscripts $`D`$ hereafter permit dependence on the fixed molecule.

## D. The bridge-energy comparison

The argument compares whole families of frames as the side length grows. It needs no continuity of the inverse with respect to the density and no bound on the occupation rank.

Write $`a_0=\sqrt n`$. A real occupation-weighted frame $`a_0 U`$, with $`\|U\|=1`$, has excess kinetic energy $`\frac12\int n|\nabla U|^2`$ above $`\frac12\int|\nabla a_0|^2`$. Its spatial one-body cap is $`\|\int n U\otimes U\|\le2`$. This follows from the two Gram operators of the same Hilbert-Schmidt map. Complex conjugate averaging permits real frames if the potential is real. The trial below is finite rank. Trace three with cap two is canonical because the occupation polytope has extreme points permutations of $`(2,1,0,\ldots)`$, realized by determinants. Thus the trial is available even in the up-projection doublet sector. A scalar attaining one-body matrix minimizes the kinetic energy at this density by cancellation of its potential energy.

Set $`C_D^*=D e^{-D}/2`$. The following computation gives a strict bridge margin. Choose unit $`b_i`$ with common overlap $`c=0.49`$, and normalize $`\sum e^{-r_i}b_i`$ to make $`U_*`$. Site concentration gives limiting cap $`1+2c=1.98`$. In bridge coordinates, longitudinal displacement $`l`$ from the midpoint and transverse displacement $`\sqrt D\,u`$, B and vacancy orthogonality give on compact windows

```math
 n\sim \pi^{-1}e^{-D-2|u|^2}\,2\cosh(2l),\qquad
 |\nabla U_*|^2\ \longrightarrow\ (1-c^2)/(\cosh(2l)+c)^2 .
```

Indeed $`r_i=D/2\pm l+|u|^2+o(1)`$ and the third site is much farther. The gradient bound everywhere is $`C\exp[-(r_{(2)}-d)]`$, by subtracting the nearest logarithmic gradient before differentiating the normalization. Up to $`R_*`$, $`n|\nabla U_*|^2\le C e^{-2r_{(2)}}`$ by B including the inner site estimate. For the nearest pair, $`r_{(2)}^2=(D/2+|l|)^2+D|u|^2`$. Applying the square-root bound once to the longitudinal part and once to the transverse part yields $`2r_{(2)}-D\ge |l|+c_0\min(|u|^2,|u|)`$ for an absolute $`c_0>0`$. This pays all tails by dominated convergence. Beyond $`R_*`$, C and the bounded trial gradient give negligible mass. Dividing the full excess integral without $`1/2`$ by $`C_D^*`$ gives the upper bound

```math
 3(1-c^2)\int_{\mathbb R}\frac{2\cosh(2l)}{(\cosh(2l)+c)^2}\,dl
 \le3(1-c^2)[\pi-2(1-(1+c)^{-2})]<4.657 ,
```

using the endpoint chord for $`(1+cx)^{-2}`$ at $`x=\operatorname{sech}(2l)`$.

Suppose a competing sequence with no odd direction attains this scale. On balls of radius $`0.30D`$ around the three old sites the density exceeds $`c_1 e^{-0.61D}`$ by B and the inner bound. Hence the unweighted frame gradient squared integral there is $`O(D e^{-0.39D})`$. Poincaré after dilation and the interior disk trace bound give exponentially small mean-square errors from unit site vectors $`v_i`$, including on the disks $`l=\pm D/4`$, $`|u|\le A`$ with any fixed $`A`$. The averages have norm tending to one since $`U`$ has unit norm. The estimates sum over coordinates with no rank factor. Site concentration and the uniform density upper bound imply $`\sum v_i\otimes v_i\le(2+o(1))\,1`$. Evenness gives $`v_2=v_3`$ by choosing reflected averages. Testing on $`v_2`$ gives $`\langle v_1,v_2\rangle=o(1)`$.

On each of the two bridges from site 1 the squared endpoint chord, divided by $`\int_{-D/4}^{D/4} dl/n`$, bounds the longitudinal integral from below. The reciprocal integral divided by $`\pi e^{D+2|u|^2}`$ tends to $`\int dl/(2\cosh(2l))=\pi/4`$, uniformly for fixed bounded transverse disks. Indeed the nearest distance is at most $`D/2-|l|+2|u|^2`$ there and B gives an integrable multiple of $`e^{-2|l|}`$ after normalization. The cylinders are disjoint. Integrate over the disks then let $`A\to\infty`$, using $`\int e^{-2|u|^2}du=\pi/2`$ in two dimensions. Each limiting squared chord is two, hence the lower bound in the same units is $`16/\pi>5.092`$. This rules out all-even minimizing frames for all sufficiently large $`D`$.
