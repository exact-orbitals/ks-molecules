# Energy and kinetic traces of normal Fock ensembles

This page makes explicit the form-trace step in [the common inverse](fractional-attainment-inverse.md).
It supports the stationary realization and the conclusion about the original
competing ensembles. The four integer proof pages use a fixed-trace matrix.
One common spatial matrix now describes the number sectors at a real mean.

## Closed forms and the reduced matrix

Let `w` be in the semibounded closable class. Choose a shift `s` for which
the one-body closed form represents a nonnegative self-adjoint operator
`A = −Δ/2 + w + s`. Use the spin identity on the two spin states. In sector
`j`, use `A_j = Σᵢ A^(i)` restricted to the antisymmetric subspace. The
vacuum has zero energy. The closed sector form is the sum of the slot forms.
To see the closure, finite spectral cutoffs in each slot approximate any
vector in the sum form norm by monotone convergence of the spectral integrals.
On each cutoff space simple tensors are dense and the forms are bounded.
Approximate the tensor factors in the one-body form core, then antisymmetrize.
Permutations preserve the sum of the slot forms, so antisymmetrizing is
continuous in the sum form norm. A compact smooth sector test belongs to
the sum form domain by the slot form identity and Fubini, using local
integrability of the potential on its compact support. Thus the sector
test-core closure agrees with the sum form used in the determinant construction.

For a normal Fock ensemble `Γ` at finite mean `N`, dephase in number and
define its spatial spin-summed reduced density matrix `Y` by expectation of
`Σᵢ B^(i)` on each number block, for bounded spatial one-body observables
`B` acting as the spin identity. For positive `B`, the expectations sum
over the blocks with bound `N‖B‖`. This is the trace pairing of the spatial
partial traces and defines `Y` of trace `N`. For a spatial rank-one
projection, the lifted number operator counts its two spin copies and is at
most two in every antisymmetric sector. Hence `0 ≤ Y ≤ 2I`. Position
multipliers give the same spin-summed density as `Γ`.

With bounded spectral truncations `A ∧ M`, the expectation of the sum of
slot energies is `Tr((A ∧ M)Y)`. Let `M` increase. In each sector and over
the ensemble, nonnegative monotone convergence gives the full energy
`Tr(A Y)`, allowing infinity. The unshifted energy subtracts `sN` when the
positive shifted trace is finite. The same argument for `−Δ/2` gives the
kinetic trace identity. Its domain consequence is important: a finite
spatial kinetic trace forces each positively weighted sector in the original
ensemble to have slot weak gradients, with finite summed kinetic energy.
This conclusion uses the original vectors, independently of any determinant
realization of their reduced matrix.

## Stationarity and the comparison with every ensemble

For the inverse matrix $`X`$, use the interval law in [fractional-mean.md](fractional-mean.md) on occupied spin orbitals. Write $`\chi_i(x,\sigma)`$ for the occupied orthonormal spin orbitals of a chosen set of size $`j`$, with orbital energies $`\varepsilon_i`$ and with continuous representatives for the spatial factors. The normalized determinant is

```math
 \Psi(X,\sigma)=\frac1{\sqrt{j!}}\sum_{\pi\in S_j}
   \operatorname{sgn}(\pi)\prod_{\ell=1}^j\chi_{\pi(\ell)}(x_\ell,\sigma_\ell).
```

Orthonormality makes the cross terms in the squared norm vanish and leaves $`j!`$ diagonal terms of norm one, proving normalization. For each position slot $`a`$, define its action witness by

```math
 G_a(X,\sigma)=\frac1{\sqrt{j!}}\sum_{\pi\in S_j}
   \operatorname{sgn}(\pi)\,\varepsilon_{\pi(a)}
        \prod_{\ell=1}^j\chi_{\pi(\ell)}(x_\ell,\sigma_\ell).
```

The energy in a given slot therefore depends on the permutation in its summand; it is not a single fixed orbital energy for that slot. For each spin component these witnesses are in $`L^2`$ by the tensor product norm and the finite sum. For **every** fixed set of spectator positions, the slot slice of $`\Psi`$ is a finite linear combination of the occupied orbitals, with coefficients obtained by evaluating their continuous representatives on the spectators. The orbital form eigen-equations imply the corresponding one-body form equation with the slice of $`G_a`$ as its action, against every compact smooth test. Equivalently, if $`q_v`$ is the closed form and $`f,g`$ are these slices, then

```math
 q_v(f+t)-q_v(f-t)=4\operatorname{Re}\langle g,t\rangle .
```

Summation over the slots is pointwise: every permutation contains each selected energy exactly once, so $`\sum_aG_a=\lambda\Psi`$, with $`\lambda=\sum_{i=1}^j\varepsilon_i`$. This gives the all-slice stationarity witness, including the zero-slot vacuum case.

For every valid shift $`s`$ the nonnegative closed sum form of the preceding section contains the determinant, since each factor belongs to the one-body form domain. The energy of each summand's slot action is shifted by $`s`$, hence the sum eigenvalue is $`\lambda+js`$, independently of the permutation. Tensor form-core approximation and antisymmetrization prove that the determinant has this closed sector form value and satisfies the polarized eigen-equation against every antisymmetric compact smooth sector test; the form difference on adding and subtracting a test $`T`$ is $`4(\lambda+js)\operatorname{Re}\langle\Psi,T\rangle`$. These are precisely the unshifted all-slice and every-valid-shift sector witnesses in [the formal representation target](../lean/Challenge.lean#L788-L804).

The law and the determinants are independent of the shift. Their matrix is $`X`$, and their density and mean follow by the marginals. If the unshifted matrix energy is $`E`$, the shifted ensemble energy is $`E+sN`$, finite and nonnegative for each valid shift. Matrix minimality plus the trace identity proves minimality against every normal Fock ensemble of the same mean, including those with infinite energy.

Conversely, if an original `Γ` minimizes for another closable `w`, take its
reduced matrix `Y`. Every feasible comparison matrix has a normal
determinant realization by the same interval construction, and shifted
energy is preserved by the trace identity. Thus `Y` minimizes in the
matrix problem for `w`. The cutoff comparison on the inverse page supplies finite kinetic
energy for `Y` and a common minimizing matrix for the two potentials. The
kinetic trace identity sends that finiteness back to the original vectors
in `Γ`. The common occupied-block argument proves uniqueness of the
potential modulo one constant. This proves the original-ensemble conclusion of the real-mean representation theorem.

## Lean correspondence

| Role | Lean module |
| --- | --- |
| Shifted sector closed energy, shifts and ensemble energy | `NoninteractingFockForm.lean`, shared declarations in `SevenDefinitions.lean` |
| Finite-slot approximation and form eigenvector testing | `SectorFiniteSliceRepresentation.lean`, `SectorClosureShift.lean`, `NormalFockStationaryTarget.lean` |
| Reduced kinetic trace and original gradient witness | `SectorReducedKinetic.lean`, `FockConditionalUniqueness.lean` |
| Countable interval marginals, realizing and shifting the one fixed stationary law | `CountableDeterminantMixture.lean`, `SlaterStationary.lean`, `NormalFockRepresentationFromClosure.lean` |
| Return normal stationary target from the pinned physical positivity inputs | `PhysicalStationaryFockRepresentation.lean` |
| Name, packaging and axiom audit for the release | `SevenDefinitions.lean`, `Solution.lean`, `Challenge.lean`, `comparator.json` |

The trace correspondence, realization and finite-kinetic conclusion concern the original Fock vectors. The trimer obstruction separately concerns one-body density-matrix representation.
