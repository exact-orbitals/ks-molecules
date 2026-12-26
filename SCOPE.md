# Scope: each claim and its Lean statement

This note pairs the claims of [STATEMENT.md](STATEMENT.md) with the Lean theorems that prove them, and says what is not claimed. The theorems are in [`lean/MolecularGround/MainTheorems.lean`](lean/MolecularGround/MainTheorems.lean), and every definition that they use is in [`lean/MolecularGround/MainDefinitions.lean`](lean/MolecularGround/MainDefinitions.lean). [`lean/Challenge.lean`](lean/Challenge.lean) has the same definitions and statements in one file that imports only Mathlib.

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

## What is not claimed

- The theorems assume strict binding. Nothing is claimed about which molecules are strictly bound, or about ground states at the ionization threshold.
- The nuclei are fixed. Nothing is claimed about moving nuclei, excited states or positive temperature.
- The density is that of all electrons. Nothing is claimed about a potential for the density of one spin.
- The potential is in $`\mathcal C_2`$. Nothing is claimed about the Kato class, about $`L^{3/2}+L^\infty`$, or about the potential far from the nuclei.
- The occupations may lie strictly between 0 and 2. Nothing is claimed about a representation by a single Slater determinant.
- Nothing is claimed about approximate exchange–correlation functionals.
