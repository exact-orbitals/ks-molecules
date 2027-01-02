# A fractional interval for stretched equilateral hydrogen

Take three clamped unit protons at equilateral side $`D`$ in $`\mathbb R^3`$, and the full Coulomb Hamiltonian with kinetic operator $`-\Delta/2`$, two spin states and no spin constraint. Omit nuclear repulsion in every sector. Use normal fermionic Fock ensembles at fixed expected particle number, zero temperature and spin-summed density. Write $`E_j`$ for the electronic infimum at integer $`j`$, $`E_0=0`$, and $`I_j=E_{j-1}-E_j`$.

**Claim.** There exist $`D_0<\infty`$ and $`0<t_0<1`$ such that for every $`D>D_0`$ and $`0<t<t_0`$, an interacting minimizer at mean $`3-t`$ has density

```math
 n=(1-t)n_3+t n_2
```

with no minimizing spatial one-body density matrix of trace $`3-t`$, cap two and density $`n`$ for any real local spin-independent $`v`$ satisfying

```math
 \int |v|f^2\le \epsilon\int|\nabla f|^2+C_\epsilon\int f^2
 \qquad(f\in H^1,\ \epsilon>0).
```

Here $`n_3`$ is the density of the real mirror-even ground member at $`M_S=1/2`$, $`n_2`$ that of the ground singlet. The mirror interchanges sites 2 and 3. At each geometry select the pair once, before varying $`t`$. Sections A–D of [the equilateral trimer estimates](fractional-trimer-estimates.md) provide the physical inputs and bridge estimates used below. We prove the fractional modifications directly.

## Exposure against all counts

§A gives the stated physical ground members, a simple positive symmetric spatial ion ground, and

```math
 E_j=-j/2-3/D+O(D^{-4})\qquad (j=2,3).
```

In particular both densities are mirror invariant. For one electron, $`E_1=-1/2-2/D+o(1/D)`$. Indeed use a quadratic partition into balls of radius $`2L`$ and the exterior of radius $`L`$ at each site, $`L=D^{3/4}`$, with gradients $`O(1/L)`$. The kinetic error is $`O(L^{-2})`$, the remote fields inside are $`-2/D+O(L/D^2)`$ and the exterior attraction is $`O(1/L)`$. The centered hydrogen lower bound and a cut-off hydrogen ground trial give the assertion.

For $`j\ge4`$ use the product partition, costing $`O(j/L^2)`$. An assignment with $`m`$ exterior labels and $`k_i`$ labels at site $`i`$ gains over $`-j/2`$ at least

```math
 c\left(m+\sum_i\lfloor k_i/2\rfloor\right)-Cj/D.
```

Each exterior electron costs at least $`1/4`$ for large $`D`$. At a site keep the repulsions of disjoint pairs. Each pair costs a fixed positive amount by §A's repeated-site argument (the atomic gap forces any zero-excess sequence to the ground product, contradicting even truncated repulsion). Drop the other repulsions. This lower bound works without statistics. The quantity in parentheses is at least $`(j-3)/2\ge j/8`$, so $`E_j+j/2\ge c'j`$ uniformly after localization.

Consequently

```math
 I_2=1/2+1/D+o(1/D)>I_3=1/2+O(D^{-4}),\qquad
 \sqrt{2I_2}-\sqrt{2I_3}=1/D+o(1/D).
```

At the exact slope $`\lambda=-I_3`$, $`E_j-\lambda j`$ equals $`-3/D+O(D^{-4})`$ at 2 and 3, exceeds it at 0 and 1, and is positive for $`j\ge4`$. Subtract the affine minorant in each sector and sum the nonnegative excesses. The affine part is integrable at finite mean. Thus at mean $`3-t`$ the weights are necessarily $`t,1-t`$ on 2 and 3 for any minimizer, and the two specified ground vectors mixed with these weights attain the minimum.

## Two scales for the ion

Use tagged fibers $`F_j(x)=\sqrt j\,\Psi_j(x,\cdot)`$ retaining spins, so $`n_j=\|F_j\|^2`$. Write $`r=|x|`$ from the centroid, $`r_i=|x-R_i|`$, $`d=\min_i r_i`$ and $`V=\sum_i1/r_i`$. The norm inequality of §B gives

```math
 (-\Delta/2+I_2-V)\|F_2\|\le0
```

by the spectator one-body bottom and positive repulsion. The norm is bounded uniformly in $`D`$ by the uniform Coulomb graph estimate of §A and tagged Sobolev embedding of §B.

For the bridges put $`s=1-32/D`$ and $`S=\sum_i e^{-s r_i}`$. Then

```math
 \|F_2\|\le C S\qquad (D\ \text{large}).
```

Indeed $`I_2-s^2/2\ge 30/D`$ for large $`D`$. For $`d\ge D/4`$ this pays $`V\le12/D`$. For $`8\le d<D/4`$ the nearest summand has extra term $`s/d`$, leaving a loss at most $`32/(Dd)+4/D`$ from $`V`$. The others are smaller by factors at most $`e^{-sD/2}`$ and their negative contributions are absorbed. The zeroth coefficient is positive for $`d\ge8`$. Fit the boundary with a fixed multiple and test the positive difference in exterior $`H^1_0`$, then use boundedness inside.

For the crossing fix $`D`$ and put $`\kappa=\sqrt{2I_3}`$, $`p=1/\kappa-1`$, $`w=e^{-\kappa r}r^p`$. For $`\kappa<a<\sqrt{2I_2}`$ the same comparison with $`e^{-ar}`$ works beyond a sufficiently large sphere since $`V\to0`$. In fact, for any $`0<b<a-\kappa`$,

```math
 \sum_{k=0}^2\|\nabla_x^k(F_2/w)\|\le C_{D,a,b}e^{-br},
 \qquad
 \sum_{k=0}^2|\nabla_x^k(t n_2/w^2)|\le C_{D,a,b}t e^{-2br}. \tag{1}
```

These are uniform exterior bounds, including weak derivatives. Two bounded-chart angular derivatives cost at most a further factor $`C_D(1+r)^2`$. In particular even on an angular interval of size $`O_D(r^{-2})`$ the added normalized density is $`o_D(r^{-4})`$. We need no relative bound dividing by the vanishing projected channel.

Here are details of the derivative estimate, also giving $`n_j\in W^{2,\infty}_{\rm loc}`$ off the nuclei for $`j=2,3`$. In full configuration space of dimension $`m=3j`$ each spin component $`u`$ obeys

```math
 \sup_{B_1}(|u|+|\nabla u|)\le C\|u\|_{H^1(B_2)}
```

in essential supremum on concentric balls. To see this, take a bounded Lipschitz $`P`$ equal to the sum of minus each electron-nucleus distance and half each pair distance, with each distance smoothly flattened to a constant past 2 and unchanged below 1. Then $`\Delta P`$ differs from twice the signed Coulomb potential by a bounded function, by the radial Laplacian in three dimensions. Thus $`\Delta(e^{-P}u)`$ is a bounded-coefficient combination of $`e^{-P}u`$ and its first derivatives, distributionally by the product rule (the second derivatives of $`P`$ are locally square integrable). Cut off on nested balls and convolve the Laplacian with the free fundamental solution. The kernel and its first derivative on bounded sets belong to $`L^{2m/(2m-1)}`$. Young's inequality improves the reciprocal integrability exponent of the function and gradient by $`1/(2m)`$ per step from $`1/2`$ down to zero.

Away from collisions let $`\ell`$ be the minimum of 1 and all electron-nucleus and pair distances. On a ball of radius $`\ell/8`$ about that point the differentiated equation bounds $`|\Delta\partial_i u|`$ by $`C\ell^{-2}\sup(|u|+|\nabla u|)`$. The interior Poisson gradient estimate gives $`|\nabla^2 u|\le C\ell^{-1}\sup(|u|+|\nabla u|)`$ there at the center. Indeed subtract the Newton potential of the source on the ball and use the center gradient bound for the harmonic remainder. Interior elliptic regularity gives smoothness away from the poles. The classical derivatives agree almost everywhere with the weak ones by the global Coulomb $`H^2`$ domain.

For fixed tag away from the nuclei, $`\ell^{-2}`$ has bounded integral on every spectator unit cube, uniformly when the tag stays a fixed distance from the nuclei. Each inverse square is integrable in one three-dimensional coordinate uniformly in the pole. Cover the spectator space by small cubes, apply the ball bound and sum their squared estimates with bounded overlap of the enlarged balls. This controls the squared tagged derivative norms through order two by $`C\int_{|x'-x|<4} (|\Psi_j|^2+|\nabla\Psi_j|^2)`$ integrated also over all spectators. For $`j=2`$ this is $`O_{D,a}(e^{-2ar})`$ by the preceding scalar bound and the eigenfunction cutoff identity with a tag cutoff on the radius-five ball. Indeed its kinetic energy is bounded by the enlarged mass using Hardy to absorb half the kinetic energy against attraction. This proves (1) by the product rule. Also $`n_2>0`$ off the nuclei by the positive spatial ion ground on collision-free configurations, hence $`n`$ is bounded below on every compact set there.

## The occupied odd line

Suppose there is a representative. Its form domain is $`H^1`$ and a shift makes the form control the kinetic energy. A finite-energy trial exists, so any minimizing matrix of the specified trace and cap has finite kinetic energy by form-norm equivalence. The proof concerns such a matrix directly.

For $`H=-\Delta/2+v`$ let $`\mu`$ be the supremum of levels below which the spectral rank is at most one. This is finite by semiboundedness and infinite dimension, and the strict rank below $`\mu`$ is at most one by monotone convergence. The lower energy bound at this trace

```math
 \mu(3-t)-2\operatorname{Tr}(H-\mu)_-
```

is approachable by filling below $`\mu`$ and placing the rest in $`[\mu,\mu+\epsilon)`$, since the cumulative rank below $`\mu+\epsilon`$ is at least two. Equality fills every line below $`\mu`$ twice and puts the remaining trace in the eigenspace at $`\mu`$ by vanishing of both hole and excess terms. This includes a possible essential threshold. Shift $`\mu`$ to zero.

Use real occupied eigenfunctions $`\phi_i`$ with weights $`a_i>0`$ after conjugation averaging. Their levels $`\epsilon_i\le0`$ are bounded. The weak equations give

```math
 \Delta n=2\sum_i a_i|\nabla\phi_i|^2+4vn-4\sum_i a_i\epsilon_i\phi_i^2.
```

Testing with a smooth multiplier times each orbital and summing is justified by the finite kinetic trace and $`\int|v|n<\infty`$. Thus $`v\le\Delta n/(4n)`$ locally almost everywhere off the nuclei. There also $`A=\sqrt n`$ satisfies $`\Delta A\ge 2vA`$ by Cauchy–Schwarz on the occupied vector.

A bottom eigenline, on full space or on the Dirichlet mirror half-space, is simple and has a positive real generator bounded below on compact interior sets off the nuclei. Indeed absolute value preserves the real ground energy. Where $`v`$ is bounded above a nonnegative ground orbital $`g`$ satisfies $`\Delta g\le c g`$ for some $`c\ge0`$. The function $`g(x)\cos(\sqrt c\,z)`$ is nonnegative superharmonic on a thin extra cylinder. The ball mean inequality (by mollification) gives a positive essential lower bound near any point of the support, hence everywhere by connectedness after removing finitely many nuclei. A sign-changing ground orbital would have both parts minimizing on disjoint supports, which proves simplicity.

The full bottom must be an eigenvalue by filling. It lies below zero since a simple bottom at zero could carry at most two electrons. Its unique line is filled twice. Reflection preserves density and kinetic energy, hence gives another minimizer of the same operator. As the matrix has only one doubly occupied line, that line is invariant. Subtracting the reflected equation on its positive generator gives mirror symmetry of $`v`$ almost everywhere. Average the matrix under reflection and choose a real parity basis.

**Why some odd trace is necessary.** If all-even minimizers existed for arbitrarily large $`D`$ and arbitrarily small positive $`t`$ jointly, take a sequence $`D\to\infty`$, $`t\to0`$. Write the weighted orbital vector as $`A U`$, $`\|U\|=1`$. Its kinetic excess above $`\frac12\int|\nabla A|^2`$, doubled, is $`\int n|\nabla U|^2`$, and $`\int n U\otimes U\le2`$ by the Gram identity in §D. The chain rule holds locally off the nuclei, and the omitted points are null. A minimizer minimizes this excess at fixed density by cancellation of the potential.

Use §D's trial $`U_*`$ with overlap $`0.49`$. Its cap norm is at most $`(1-t)(1.98+o(1))+2t<2`$ eventually. Its doubled excess divided by $`D e^{-D}/2`$ is at most $`4.657+o(1)`$. Indeed §D gives the neutral bound. For the ion, §D's gradient bound and the uniform comparison above give

```math
 n_2|\nabla U_*|^2\le C e^{-2s d} e^{-2(r_{(2)}-d)}
 \le C e^{-2s r_{(2)}}
```

with $`r_{(2)}`$ the second-nearest distance. For each nearest pair use longitudinal and scaled transverse coordinates $`l,\sqrt D\,u`$ of §D. There $`2r_{(2)}-D\ge |l|+c\min(|u|^2,|u|)`$, the Jacobian is $`D`$ and $`sD=D-32`$. Thus the ion integral is $`O(D e^{-D})`$ before multiplication by $`t`$.

Conversely $`n\ge(1-t)n_3`$ gives $`\int n_3|\nabla U|^2=O(D e^{-D})`$ and $`\int n_3 U\otimes U\le 2/(1-t)`$. These are the two inputs to §D's lower bound. Explicitly, on the radius-$`0.30D`$ site balls the lower density bound for $`n_3`$ gives an exponentially small unweighted gradient norm. The frame extends in $`H^1`$ across each omitted point by boundedness and vanishing cutoff cost. §D's Poincaré and disk trace estimates therefore give unit site vectors $`v_i`$ with vanishing mean-square errors on the bridge end disks, uniformly in rank. Site concentration gives

```math
 \sum_i v_i\otimes v_i\le(2/(1-t)+o(1))\,1.
```

Reflection identifies $`v_2=v_3`$. Testing on $`v_2`$ forces $`\langle v_1,v_2\rangle=o(1)`$. Hence both squared endpoint chords from site 1 tend in mean to two. §D's reciprocal integrals for $`n_3`$ on the two disjoint cylinders give the lower limit $`16/\pi`$ in the same units, unchanged by the factor $`1-t`$ tending to one. This contradicts the trial bound. The sequence argument gives a single $`D_0,t_0`$ for the stated range.

Consequently positive trace occurs in the odd sector at zero. By odd extension this is the Dirichlet bottom on $`y>0`$, with a positive eigenfunction $`h`$ as above. Its positive occupation implies $`h\le C A`$. Since $`\Delta h=2vh`$, the ratio satisfies

```math
 L(h/A)\le0,\qquad L=n^{-1}\operatorname{div}(n\nabla)=\Delta+2\nabla\log A\cdot\nabla
```

weakly off the nuclei in the half-space.

## Comparison through the crossing

Fix $`D,t`$ now. All constants may depend on the molecule, mixture and putative representative. On the angular rectangle inside $`y>0`$ of §C, put

```math
 U_{\rm ph}=(\sqrt{1-t}\,F_3,\sqrt t\,F_2)/w,\qquad
 T=\|U_{\rm ph}\|=A/w,\qquad L_w=\Delta+2\nabla\log w\cdot\nabla .
```

Let $`B`$ denote the projection in §C of $`F_3/w`$ onto the true ion ground with the up tag. In the scaled polar chart $`(\xi,\zeta)=D(\omega_x,\omega_y)`$, §C gives $`|B|\le C`$, $`c\le\partial_\xi B\le C`$ after choosing sign, and a transverse root in the rectangle at every sufficiently large $`r`$ and each latitude in a fixed subinterval. Take nested patches with a uniform margin around these roots, using the strict opposite signs in §C. The orthogonal remainder is $`O_D(r^{-2})`$. Thus by (1)

```math
 T\le C,\qquad |\nabla U_{\rm ph}|\ge c/r,\qquad
 T^2=(1-t)B^2+O_D(r^{-4})
```

uniformly across the interval. The projected slope is multiplied only by $`\sqrt{1-t}`$ in the direct sum.

Crucially the direct sum also gives

```math
 \langle U_{\rm ph},L_w U_{\rm ph}\rangle\ge -C T^2/r^2.
```

Indeed conjugating each tagged equation subtracts $`\Delta w/(2w)=I_3-1/r+p(p+1)/(2r^2)`$ from its spectator form before doubling. §C bounds the three-electron form below by $`I_3-1/r-C_D/r^2`$. The other form is at least $`I_2-V`$, larger than the subtracted quantity for large $`r`$ by the strict gap. This avoids differentiating any ratio with $`B`$ in the denominator.

For $`0<\beta<1`$, differentiate $`T^2=\langle U_{\rm ph},U_{\rm ph}\rangle`$, use $`L=L_w+2\nabla\log T\cdot\nabla`$, and the chain rule for the positive function $`T`$. This gives

```math
 LT^\beta\ge -C T^\beta/r^2+
 \beta T^{\beta-2}\big(|\nabla U_{\rm ph}|^2+\beta|\nabla T|^2\big).
```

All operations are local on sets with $`T`$ bounded below, using tagged $`H^2`$ and the local bounds above. Choose smooth angular $`\alpha\ge0`$ vanishing on a smaller crossing patch and larger than $`1+2\sup T^\beta`$ near the sides. Then

```math
 f=\big(1+(1+K/r)T^\beta-\alpha\big)_+
```

satisfies $`Lf\ge0`$ sufficiently far out. Indeed the angular loss is at most $`C/r^2+C|\nabla T|/(rT)`$. Absorbing the gradient by a fraction of the square costs $`CT^{-\beta}/r^2`$, dominated at small $`T`$ by $`cT^{\beta-2}/r^2`$. Cross terms from the radial multiplier cost another fraction and $`CK^2T^\beta/r^4`$. The gain $`2K(\kappa-p/r)T^\beta/r^2`$ pays the remaining losses where $`T`$ is bounded away from zero by choosing $`K`$ large then $`r`$ large. Convex positive-part truncation preserves the inequality.

A small multiple of $`f`$ lies below $`h/A`$ near the inner boundary by compact positivity. It vanishes near the sides. Test the positive difference with itself times a squared radial cutoff in divergence form. The error is bounded by a constant times $`R^{-2}\int_{R<r<2R}n`$ since the difference is bounded. The positive part thus has zero gradient and vanishes near the inner boundary, so it is zero. On the smaller patch we obtain $`c A\le h\le C A`$ almost everywhere.

At the transverse root, $`A\le Cw/r^2`$. At displacement $`K_0/r^2`$ in $`\xi`$ the lower slope gives $`A\ge c K_0 w/r^2`$. The comparisons pass to the point values along almost every such slice by one-dimensional Sobolev continuity and continuity of $`A`$. Choose $`K_0`$ for a factor two in $`h`$. The physical arc has length at most $`C K_0/r`$. Its integral of $`|\partial_{\rm arc}\log h|^2`$ is at least $`c r`$ by Cauchy–Schwarz. The area element dominates $`c r`$ times arclength times $`d\zeta`$. Thus these intervals alone cost at least $`c R^3`$ in logarithmic gradient energy over a fixed positive latitude range and $`R<r<2R`$.

Finally section C of the trimer estimates gives $`L_wB=O_D(r^{-2})`$. Use the following logarithmic annulus test, which is also the route of the formal proof. Testing with $`B`$ times a squared enlarged annular and angular cutoff gives $`\int|\nabla B|^2\le C R^2`$ on the working patch and annulus, by integrating the drift against $`B^2`$ (divergence $`O(1/R)`$). Multiply a smooth inner cutoff of gradient $`O(1/R)`$ by $`\psi(B/\eta)`$ with $`\psi`$ smooth, compactly supported and one near zero. The resulting $`0\le\chi\le1`$ equals one on the intervals for fixed $`\eta>0`$ and large $`R`$, by the upper slope. The lower slope bounds the support volume by $`C\eta R^3`$, while $`\int|\nabla\chi|^2\le C(R+\eta^{-2}R^2)`$. Test the weak equation for $`h`$ with $`\chi^2/h`$, admissible by compact positivity and the form bound. This gives

```math
 c R^3\le\int\chi^2|\nabla\log h|^2
 \le4\int v_+\chi^2+4\int|\nabla\chi|^2.
```

The assumed bound with fixed $`\epsilon`$ implies $`c\le C_v\eta`$ after division by $`R^3`$ and $`R\to\infty`$ at fixed $`\eta`$. Sending $`\eta\downarrow0`$ contradicts this. No convergence of potentials, uniform regularity of the odd orbital at infinity or lower floor for the projected channel has been assumed.

## In Lean

The release target `sharpUniformTrimerClass` in [Solution.lean](../lean/Solution.lean) applies `uniformTrimerObstruction` in [TrimerObstruction.lean](../lean/MolecularGround/Fractional/TrimerObstruction.lean). The physical inner-ratio premise is closed by `physicalInnerRatio_of_mixedLower`.

| Mathematical input | Representative Lean modules and anchors under `release/lean/MolecularGround/Fractional/` |
| --- | --- |
| Physical ground selection, count exposure and mixture | `TrimerPhysicalExchange.lean:136` (`eventually_neutral_member`), `TrimerGroundWitness.lean:90` (`exists_real_ionSinglet`), `TrimerPenalizedShift.lean:404` (`uniform_high_sectors`), `TrimerSectorExposure.lean:114` (`exposed_of_bounds`), `TrimerPhysicalMixture.lean:24,65` (physical pair and mixture) |
| Relative neutral bridge estimates, uniform ion cost, even-frame exclusion | `TrimerIonBridgePhysical.lean`, `TrimerCylinderAnchors.lean`, `TrimerCylinderSeparation.lean:44` (`eventually_physical_bridge_separation`). Lean uses the strict bounds $`4657/1000`$ and $`24/5`$ times the bridge scale. |
| Positive odd carrier after reflection, gauge and almost-everywhere normalization | `TrimerOneBodyMirror.lean`, `TrimerPhysicalOddBridge.lean:112`, `TrimerPhysicalOddRatio.lean:22`, `TrimerOddAbsoluteGenerator.lean:92` |
| Matching and signed slope on the actual mirror pair | `TrimerPhysicalMatchingSphere.lean:53`, `TrimerSignedMatchingCrossing.lean:20`, `TrimerProjectedPhysicalAnnuli.lean` |
| Fixed-geometry tails and odd upper amplitude at the signed zero | `TrimerPhysicalOrthogonalChannel.lean:27,116`, `TrimerIonFarDecay.lean:115`, `TrimerPhysicalOddZeroUpper.lean:18,61` |
| Fractional direct sum and lower bound | `TrimerMixedTaggedFloor.lean:70`, `TrimerPhysicalOddLower.lean:20`, `TrimerPhysicalInnerRatio.lean:18` |
| Logarithmic annular contradiction and uniform placement | `TrimerCenteredObstruction.lean:97,163`, `TrimerMatchingTerminal.lean:22`, `TrimerPhysicalTerminalStrip.lean:19`, `TrimerLogCutoffFamily.lean`, `TrimerLogGradientTest.lean:159`, `TrimerRigidRepresentation.lean:147`, `TrimerUniformTransport.lean:14` |

