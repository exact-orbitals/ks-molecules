# Scope: each claim and its Lean statement

This note pairs the claims of [STATEMENT.md](STATEMENT.md) with the Lean theorems that prove them, and says what is not claimed. The four strictly bound proofs are in [`lean/MolecularGround/MainTheorems.lean`](lean/MolecularGround/MainTheorems.lean). [`lean/Solution.lean`](lean/Solution.lean) is the Comparator solution module: it supplies all ten theorems, including the two imported from [`ExpandedMeanSolution.lean`](lean/MolecularGround/Fractional/ExpandedMeanSolution.lean). Their shared definitions are in [`lean/MolecularGround/SevenDefinitions.lean`](lean/MolecularGround/SevenDefinitions.lean); the weak Laplacian and positive regular density predicates are in [`lean/MolecularGround/Statements/Density.lean`](lean/MolecularGround/Statements/Density.lean). [`lean/Challenge.lean`](lean/Challenge.lean) has the same definitions and statements in one file that imports only Mathlib.

| Statement | Lean theorem |
| --- | --- |
| 1, existence | `MolecularGround.exists_ground_state` |
| 2, finite dimension | `MolecularGround.ground_states_finite` |
| 3, exponential decay | `MolecularGround.ground_states_decay` |
| 4, Kohn–Sham potential | `MolecularGround.ground_density_representation` |

Each theorem takes a molecule `mol : Molecule`, a number `n : ℕ` and the hypothesis `groundEnergy mol (n + 1) < groundEnergy mol n`. The number of electrons is `n + 1`, so it is at least one. The only other hypothesis is `IsGroundDensity mol (n + 1) ρ` in the fourth theorem. Each theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

| Text | Lean |
| --- | --- |
| Nuclei | `Molecule`: finitely many distinct positions with positive real charges |
| $`V`$ | `Molecule.potential`, with a plus sign. An electron has the energy $`-V`$ |
| Wave function | `State mol n`: antisymmetric, with a component in $`H^1`$ for each choice of the spins |
| Energy, $`E_N`$ | `State.energy`, `groundEnergy`. For no electrons $`E_0=0`$ |
| Ground state | `State.IsGround`: normalized and of least energy |
| Density of a ground state, pure or mixed | `IsGroundDensity`: countably many ground states with weights of sum one, and the expected number of electrons in every measurable region |
| $`\mathcal C_2`$ | `InClosableClass ℂ v` |
| Closed form of $`q_v`$ | `HasClosedFormValue v f E`: `f` is in the domain, and the closed form has the value `E` at `f` |
| Density matrix, its density, kinetic energy and energy | `DensityMatrix ℂ N`, `HasDensity`, `HasKineticEnergy`, `HasEnergy` |
| $`v`$ represents $`\rho`$ | `Represents ℂ N v ρ` |

**Infinite energies.** In Lean the energy of a density matrix is a relation, `γ.HasEnergy v E`. It holds for no `E` if the energy is infinite. A minimizer has a finite energy that is at most the energy of every density matrix with a finite one.

**No empty statements.** Ground states exist by statement 1, so statements 2, 3 and 4 are not about an empty set. A molecule without nuclei does not satisfy the hypothesis, because all its energies are zero.

## Statement 4

`ground_density_representation mol n h ρ hρ` gives functions `ρ' v : R3 → ℝ` with these properties.

| Text | Lean |
| --- | --- |
| (a) $`\rho`$ is continuous after a change on a null set | `ρ' =ᵐ[volume] ρ`, `Continuous ρ'` |
| (a) it is positive at every point | `∀ x, 0 < ρ' x` |
| (b) $`v\in\mathcal C_2`$ represents it | `InClosableClass ℂ v`, `Represents ℂ (n + 1) v ρ'` |
| (c) $`v+V`$ is essentially bounded on every compact set | `IsLocallyBounded (fun x => v x + mol.potential x)` |
| (c) $`v`$ is smooth off the nuclei | `ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ` |
| (d) $`v`$ is unique up to a constant | `∀ v', InClosableClass ℂ v' → Represents ℂ (n + 1) v' ρ' → ∃ c : ℝ, v' =ᵐ[volume] fun x => v x + c` |

A potential represents a function if and only if it represents every function that is equal to it almost everywhere, so (b) and (d) are statements about $`\rho`$ itself.

## Theorem 2 of the integer preprint: positive regular density

The separate target [`MolecularGround.positive_regular_density_representation`](lean/MolecularGround/PositiveRegularDensityRepresentation.lean) takes `mol : Molecule`, `N : ℕ`, `1 ≤ N`, `ρ : R3 → ℝ`, `IsRegularDensity mol N ρ` and `∀ x, 0 < ρ x`. The regularity predicate includes integrability and mass $`N`$, local Lipschitz continuity, the weak H¹ gradient of the square root, a locally integrable distributional Laplacian whose sum with $`4V\rho`$ is locally essentially bounded, and smoothness off the nuclei. The conclusion is `InClosableClass ℂ v`, `Represents ℂ N v ρ`, local boundedness of $`v+V`$, smoothness away from nuclei and uniqueness up to a constant. No interacting ground-state or binding assumption is present. The proof of statement 4 now invokes this same theorem directly. See [Integer preprint, Theorem 2](https://hexagonmath.org/2701.01021v1).

## What is not claimed by the four strictly bound integer-sector statements

- The theorems assume strict binding. Nothing is claimed about which molecules are strictly bound, or about ground states at the ionization threshold.
- The nuclei are fixed. Nothing is claimed about moving nuclei, excited states or positive temperature.
- The density is that of all electrons. Nothing is claimed about a potential for the density of one spin.
- The potential is in $`\mathcal C_2`$. These four statements do not classify the Kato or Lieb classes, or the behavior far from the nuclei. The new fractional trimer statement below separately excludes the three narrower classes.
- The occupations may lie strictly between 0 and 2. Nothing is claimed about a representation by a single Slater determinant.
- Nothing is claimed about approximate exchange–correlation functionals.

## Fractional mean statements

The additional statements concern normal Fock ensembles at fixed real mean, not the fixed-integer variational problem above. [Challenge.lean](lean/Challenge.lean) specifies the five fractional targets. All five are compared through `Solution.lean`. Their declarations and proof roots are in the `MolecularGround.Fractional` namespace; the declaration links below show where each theorem is defined.

| Claim in STATEMENT.md | Challenge proposition | Theorem declaration | Proof root |
| --- | --- | --- | --- |
| Attainment at real mean | `PhysicalRealMeanAttainment` | [`physicalRealMeanAttainment`](lean/Solution.lean) | `physical_real_mean_attainment` |
| Stationary scalar representation at real mean | `PhysicalRealMeanRepresentation` | [`physicalRealMeanRepresentation`](lean/Solution.lean) | `normal_fock_physical_representation_verified` |
| Uniform physical trimer exclusion | `SharpUniformTrimerClass` | [`sharpUniformTrimerClass`](lean/Solution.lean) | `uniformTrimerObstruction` |
| Attainment and representation given strict count | `0 < N` and `∃ r : ℕ, ⌈N⌉₊ ≤ r ∧ groundEnergy mol r < groundEnergy mol (r - 1)` | [`physicalRealMeanOfStrictCount`](lean/MolecularGround/Fractional/ExpandedMeanSolution.lean) | [`physical_real_mean_of_strictCount`](lean/MolecularGround/Fractional/StrictCountPhysicalRepresentation.lean) |
| Plateau infimum and threshold attainment | `0 < N` and negation of the strict-count condition | [`physicalRealMeanPlateau`](lean/MolecularGround/Fractional/ExpandedMeanSolution.lean) | [`physical_real_mean_plateau`](lean/MolecularGround/Fractional/ExpandedMeanPlateau.lean) |

The first two (up-to-neutrality) quantified propositions take `mol : Molecule` and `N : ℝ` with `0 < N` and `N ≤ totalCharge mol`. The second also takes every normal Fock ensemble `Γ` and density `ρ`, under precisely `Γ.IsGround mol N` and `Γ.HasDensity ρ`. Attainment alone does not assert existence of a density as a separate headline. The third statement's representing object is a minimizing one-body density matrix, not an asserted Lean equivalence to arbitrary Fock representations. The neutral member is selected, not asserted unique. The third has no conditional spectral or tail hypothesis: it quantifies over sufficiently large equilateral geometries of three unit charges and asserts the existence of the selected two- and three-electron ground states before quantifying over every small positive ion weight.

In fractional statements 1 and 4, `PhysicalAttainment` asserts attainment at the integer energy envelope and `HasBoundSupport` for every minimizing ensemble. The latter explicitly states that the occupied number support is finite and every occupied nonvacuum sector is strictly bound; both are therefore included in the two Comparator targets. The additional assertion that every occupied normalized number component lies in the sector ground space is proved by separate Lean lemmas, rather than being an explicit conjunct of those targets: [`FockEnsemble.exists_normalizedGroundComponent`](lean/MolecularGround/Fractional/FockPhysicalGroundDensity.lean) and [`physicalAttainmentAndComponents_of_strictCount`](lean/MolecularGround/Fractional/StrictCountAttainment.lean).

The fourth theorem gives `PhysicalAttainment mol N` and the entire `NormalFockStationaryTarget` for all `Γ`, `ρ` satisfying `Γ.IsGround mol N` and `Γ.HasDensity ρ`, under its strict-count condition. The fifth theorem asserts equality of `integerEnergyEnvelope mol N` with `⨅ n, groundEnergy mol n` and equality of the infimum over finite ensemble energies with that envelope. Its attainment equivalence is exactly `∃ n : ℕ, ⌈N⌉₊ ≤ n ∧ ∃ r : State mol n, r.IsGround`; moreover every minimizing ensemble has a positively occupied count at or above that ceiling with equal predecessor energy and an actual sector ground state. It does not include `NormalFockStationaryTarget`.

| Definition in the text | Lean definition |
| --- | --- |
| Normal ensemble and number distribution | `FockEnsemble`, `FockEnsemble.blockWeight`, `FockEnsemble.HasMean` |
| Density | `FockEnsemble.HasDensity` |
| Interacting minimizing state and convex envelope | `FockEnsemble.IsGround`, `integerEnergyEnvelope`, `PhysicalAttainment` |
| Stationary determinant ensemble with finite kinetic energy, potential regularity, uniqueness | `NormalFockStationaryTarget` and `SlaterLaw` |
| Closable class and ground density-matrix representation | `InClosableClass`, `Represents` (at real trace) |
| Three excluded classes | `InInfinitesimalClass`, `InGlobalKatoClass`, `InLiebClass` |
| Actual selected physical pair and ground mixture | `EquilateralTrimer.IsNeutralMember`, `EquilateralTrimer.IsIonSinglet`, `FockEnsemble.IsTrimerMixture`, `UniformTrimerObstruction` |

**What is not claimed.** Attainment at real mean does not imply that successive integer interacting energies are convex, nor that all minimizing interacting ensembles mix only adjacent integer sectors. The adjacent counts occur in the *noninteracting* stationary determinant law. Above-neutral real means are covered by the same attainment and representation conclusion if a strict drop occurs at some count at or above the ceiling of the mean. On the plateau, attainment depends on actual threshold ground states; their existence, density positivity and representability are not asserted universally. The earlier fixed-integer theorem still covers every strictly bound negative ion. Neither theorem gives a positive-temperature or spin-resolved potential. The trimer result specifies one family of actual density mixtures near mean three, not all fractional-electron densities. The uniqueness conclusion concerns the scalar potential up to a constant, not uniqueness of individual orbitals or decompositions of the density.
