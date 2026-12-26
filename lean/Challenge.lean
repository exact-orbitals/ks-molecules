module

public import Mathlib

/-!
# The main theorems

The main theorems, with every definition that they use. This file imports only Mathlib. The
definitions are the text of `MolecularGround/MainDefinitions.lean`. The proofs are in the library
`MolecularGround`, and `Solution.lean` imports them.

All four theorems assume that the ground-state energy of `n + 1` electrons is below that of `n`
electrons. This is impossible without a nucleus, since then all these energies are zero.

**Units.** Atomic units: the kinetic energy is `-½Δ`, and two electrons at distance `r` repel with
the energy `1/r`.

**Two layers.** The first part is about functions of one position in `ℝ³`: potentials, their
operators and one-body density matrices. The number field `𝕜` is `ℂ` in the main theorems. The
second part is about `n` electrons with spin in the field of fixed nuclei.

**Operators.** An operator `-½Δ + v` is described by its quadratic form on smooth functions with
compact support and by the closure of this form. A state of `n` electrons is a wave function
together with its weak gradient, and its energy is the value of the Coulomb form.

**Divergent integrals.** In Lean the integral of a function that is not integrable and the sum of a
family that is not summable are zero. Every definition below that integrates or sums therefore
carries the condition that gives the value its meaning, or it takes its value in the extended real
numbers.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Weak derivatives -/

section WeakDerivatives

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative `∂f/∂xᵢ`. -/
def partialDeriv (i : ι) (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- A test function: smooth, with compact support. -/
structure IsTest (f : EuclideanSpace ℝ ι → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

/-- `g i` is the weak derivative `∂f/∂xᵢ` for every `i`, by integration by parts against real test
functions. -/
def HasWeakGradient (f : EuclideanSpace ℝ ι → F) (g : ι → EuclideanSpace ℝ ι → F) : Prop :=
  ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → ∀ i,
    ∫ x, partialDeriv i η x • f x = -∫ x, η x • g i x

/-- `f` is in the Sobolev space `H¹`, with the weak gradient `g`. -/
structure HasH1Gradient (f : EuclideanSpace ℝ ι → F) (g : ι → EuclideanSpace ℝ ι → F) :
    Prop where
  memLp : MemLp f 2 volume
  memLp_gradient : ∀ i, MemLp (g i) 2 volume
  weak : HasWeakGradient f g

end WeakDerivatives

/-! ## Potentials and their operators -/

/-- Physical space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

section OneBody

variable {𝕜 : Type} [RCLike 𝕜]

/-- `f` is essentially bounded on every compact set. -/
def IsLocallyBounded (f : R3 → ℝ) : Prop :=
  ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → |f x| ≤ C

/-- The form `q_v(f) = ½ ∫ |∇f|² + ∫ v |f|²` of the operator `-½Δ + v` on test functions. Both
integrals converge if `v` is locally integrable. -/
def potentialForm (v : R3 → ℝ) (f : R3 → 𝕜) : ℝ :=
  1 / 2 * (∫ x, ∑ i, ‖partialDeriv i f x‖ ^ 2) + ∫ x, v x * ‖f x‖ ^ 2

/-- Convergence in `L²(ℝ³)`. -/
def TendstoL2 (f : ℕ → R3 → 𝕜) (g : R3 → 𝕜) : Prop :=
  Tendsto (fun k => eLpNorm (f k - g) 2 volume) atTop (𝓝 0)

/-- A sequence of test functions with `q_v(f_k - f_l) → 0`. For a form that is bounded below, such
a sequence with a limit in `L²` is Cauchy for the norm of the form. -/
def IsFormCauchy (v : R3 → ℝ) (f : ℕ → R3 → 𝕜) : Prop :=
  (∀ k, IsTest (f k)) ∧
    Tendsto (fun p : ℕ × ℕ => potentialForm v (f p.1 - f p.2)) atTop (𝓝 0)

variable (𝕜) in
/-- The class `𝒞₂` of potentials: `v` is locally integrable, and the form `q_v` on test functions
is bounded below and closable in `L²(ℝ³)`. Such a potential has a self-adjoint operator
`H_v = -½Δ + v`, the operator of the closure of `q_v`. -/
structure InClosableClass (v : R3 → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrable v volume
  bddBelow : ∃ c : ℝ, ∀ f : R3 → 𝕜, IsTest f → -c * ∫ x, ‖f x‖ ^ 2 ≤ potentialForm v f
  closable : ∀ f : ℕ → R3 → 𝕜, IsFormCauchy v f → TendstoL2 f 0 →
    Tendsto (fun k => potentialForm v (f k)) atTop (𝓝 0)

/-- `f` is in the domain of the closure of `q_v`, and the closed form has the value `E` at `f`. -/
def HasClosedFormValue (v : R3 → ℝ) (f : R3 → 𝕜) (E : ℝ) : Prop :=
  ∃ u : ℕ → R3 → 𝕜, IsFormCauchy v u ∧ TendstoL2 u f ∧
    Tendsto (fun k => potentialForm v (u k)) atTop (𝓝 E)

variable (𝕜) in
/-- A one-body density matrix `γ = ∑ᵢ nᵢ |φᵢ⟩⟨φᵢ|` of `N` noninteracting electrons, summed over
spin: orthonormal orbitals with occupations between `0` and `2` and trace `N`. By the spectral
theorem every trace-class `γ` with `0 ≤ γ ≤ 2` and `Tr γ = N` has this form. An orbital with
occupation zero carries no condition. -/
structure DensityMatrix (N : ℕ) where
  orbital : ℕ → R3 → 𝕜
  occupation : ℕ → ℝ
  memLp : ∀ i, occupation i ≠ 0 → MemLp (orbital i) 2 volume
  orthonormal : ∀ i j, occupation i ≠ 0 → occupation j ≠ 0 →
    ∫ x, inner 𝕜 (orbital i x) (orbital j x) = if i = j then 1 else 0
  occupation_nonneg : ∀ i, 0 ≤ occupation i
  occupation_le_two : ∀ i, occupation i ≤ 2
  trace : HasSum occupation N

namespace DensityMatrix

variable {N : ℕ} (γ : DensityMatrix 𝕜 N)

/-- `ρ` is the density of `γ`: `ρ(x) = ∑ᵢ nᵢ |φᵢ(x)|²` for almost every `x`. -/
def HasDensity (ρ : R3 → ℝ) : Prop :=
  ∀ᵐ x, HasSum (fun i => γ.occupation i * ‖γ.orbital i x‖ ^ 2) (ρ x)

/-- The kinetic energy of `γ` is `T = ½ ∑ᵢ nᵢ ∫ |∇φᵢ|²`. -/
def HasKineticEnergy (T : ℝ) : Prop :=
  ∃ g : ℕ → Fin 3 → R3 → 𝕜,
    (∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i)) ∧
    HasSum (fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T

/-- The energy of `γ` in the potential `v` is `Tr H_v γ = E`: every occupied orbital is in the
domain of the closed form, with the value `eᵢ`, and `∑ᵢ nᵢ eᵢ = E`. If this holds for no `E`, the
energy is infinite. -/
def HasEnergy (v : R3 → ℝ) (E : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ i, γ.occupation i ≠ 0 → HasClosedFormValue v (γ.orbital i) (e i)) ∧
    HasSum (fun i => γ.occupation i * e i) E

/-- `γ` minimizes `Tr H_v γ` among all density matrices of `N` electrons. -/
def IsGround (v : R3 → ℝ) : Prop :=
  ∃ E, γ.HasEnergy v E ∧ ∀ (γ' : DensityMatrix 𝕜 N) (E' : ℝ), γ'.HasEnergy v E' → E ≤ E'

end DensityMatrix

variable (𝕜) in
/-- The potential `v` represents the density `ρ` of `N` electrons: some minimizer of the energy
`Tr H_v γ` has the density `ρ` and finite kinetic energy. -/
def Represents (N : ℕ) (v ρ : R3 → ℝ) : Prop :=
  ∃ γ : DensityMatrix 𝕜 N, γ.IsGround v ∧ γ.HasDensity ρ ∧ ∃ T, γ.HasKineticEnergy T

end OneBody

/-! ## Electrons in the field of fixed nuclei -/

/-- Finitely many nuclei at distinct fixed positions, with real positive charges. -/
structure Molecule where
  numNuclei : ℕ
  position : Fin numNuclei → R3
  charge : Fin numNuclei → ℝ
  position_injective : Function.Injective position
  charge_pos : ∀ a, 0 < charge a

/-- The potential `V(x) = ∑ₐ Zₐ / |x - Rₐ|` of the nuclei. An electron has the energy `-V`. -/
def Molecule.potential (mol : Molecule) (x : R3) : ℝ :=
  ∑ a, mol.charge a / dist x (mol.position a)

/-- Configurations of `n` electrons. The coordinate `(j, a)` is the Cartesian component `a` of the
position of electron `j`. -/
abbrev Config (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

/-- The position of electron `j`. -/
def pos {n : ℕ} (x : Config n) (j : Fin n) : R3 := WithLp.toLp 2 fun a => x (j, a)

/-- The configuration in which electron `j` has the position that electron `π j` has in `x`. -/
def permute {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n) : Config n :=
  WithLp.toLp 2 fun q => x (π q.1, q.2)

/-- Spin configurations: `0` is up and `1` is down. -/
abbrev Spins (n : ℕ) := Fin n → Fin 2

/-- The Coulomb energy `-∑ⱼ V(xⱼ) + ∑_{j<k} 1/|xⱼ - xₖ|` of `n` electrons at fixed positions. -/
def Molecule.coulombEnergy (mol : Molecule) {n : ℕ} (x : Config n) : ℝ :=
  -(∑ j, mol.potential (pos x j)) +
    ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0

/-- Pauli's principle: exchanging electrons, positions and spins together, multiplies `ψ` by the
sign of the permutation. -/
def IsAntisymmetric {n : ℕ} (ψ : Spins n → Config n → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (σ : Spins n),
    ∀ᵐ x, ψ (σ ∘ π) (permute π x) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ σ x

/-- A wave function of `n` electrons with spin, of finite energy: antisymmetric and in `H¹`. By
Hardy's inequality the last condition holds for every such function. It is stated because the
energy below is then visibly an integral that converges. -/
structure State (mol : Molecule) (n : ℕ) where
  ψ : Spins n → Config n → ℂ
  grad : Spins n → Fin n × Fin 3 → Config n → ℂ
  hasH1Gradient : ∀ σ, HasH1Gradient (ψ σ) (grad σ)
  antisymmetric : IsAntisymmetric ψ
  integrable_coulomb : ∀ σ, Integrable fun x => mol.coulombEnergy x * ‖ψ σ x‖ ^ 2

namespace State

variable {mol : Molecule} {n : ℕ} (s : State mol n)

/-- `s` is normalized. -/
def IsNormalized : Prop := ∑ σ, ∫ x, ‖s.ψ σ x‖ ^ 2 = 1

/-- The energy `⟨ψ, H_n ψ⟩` of `s`. -/
def energy : ℝ :=
  ∑ σ, ∫ x, (1 / 2 * ∑ q, ‖s.grad σ q x‖ ^ 2 + mol.coulombEnergy x * ‖s.ψ σ x‖ ^ 2)

/-- The expected number of electrons in the region `A`. -/
def electronsIn (A : Set R3) : ℝ :=
  ∑ σ, ∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) * ‖s.ψ σ x‖ ^ 2

end State

/-- The ground-state energy `E_n` of `n` electrons, the infimum of the energy over the normalized
states. For `n = 0` it is `0`. -/
def groundEnergy (mol : Molecule) (n : ℕ) : EReal :=
  ⨅ s : {s : State mol n // s.IsNormalized}, (s.1.energy : EReal)

/-- `s` is a ground state: normalized and of least energy. -/
def State.IsGround {mol : Molecule} {n : ℕ} (s : State mol n) : Prop :=
  s.IsNormalized ∧ (s.energy : EReal) = groundEnergy mol n

/-- `ρ` is the density of a ground state, pure or mixed. The mixed state is
`∑ₖ wₖ |sₖ⟩⟨sₖ|` with ground states `sₖ` and weights `wₖ ≥ 0` of sum `1`. By the spectral theorem
every density matrix of trace one on the space of the ground states has this form. The integral of
`ρ` over a region is the expected number of electrons there. -/
def IsGroundDensity (mol : Molecule) (n : ℕ) (ρ : R3 → ℝ) : Prop :=
  ∃ (w : ℕ → ℝ) (s : ℕ → State mol n),
    (∀ k, 0 ≤ w k) ∧ HasSum w 1 ∧ (∀ k, (s k).IsGround) ∧ Integrable ρ ∧
    ∀ A, MeasurableSet A → HasSum (fun k => w k * (s k).electronsIn A) (∫ x in A, ρ x)

/-! ## The main theorems -/

/-- Below the ionization threshold a molecule with `n + 1` electrons has a ground state. -/
theorem exists_ground_state (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) : ∃ s : State mol (n + 1), s.IsGround := by
  sorry

/-- Below the ionization threshold the ground states of a molecule span a space of finite dimension:
for some `d` no `d` ground states are orthonormal. -/
theorem ground_states_finite (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ d : ℕ, ∀ s : Fin d → State mol (n + 1), (∀ i, (s i).IsGround) →
      ¬ ∀ i j, ∑ σ, ∫ x, inner ℂ ((s i).ψ σ x) ((s j).ψ σ x) = if i = j then 1 else 0 := by
  sorry

/-- Below the ionization threshold all ground states of a molecule decay exponentially, with one
common rate. -/
theorem ground_states_decay (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ b > 0, ∀ s : State mol (n + 1), s.IsGround →
      ∀ σ, MemLp (fun x => Real.exp (b * ‖x‖) • s.ψ σ x) 2 volume := by
  sorry

/-- **Every ground density of a molecule has a Kohn–Sham potential.** Take finitely many fixed
nuclei and `n + 1` electrons whose ground-state energy is below that of `n` electrons. Let `ρ` be
the density of a ground state, pure or mixed. Then `ρ` has a continuous representative, positive at
every point, and there is a potential `v` in the class `𝒞₂` for which some minimizer of the energy
of `n + 1` noninteracting electrons has the density `ρ` and finite kinetic energy. The sum of `v`
and the potential of the nuclei is locally bounded, and `v` is smooth off the nuclei. Among all
potentials in `𝒞₂` that represent `ρ` in this way, `v` is unique up to a constant. -/
theorem ground_density_representation (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) (ρ : R3 → ℝ)
    (hρ : IsGroundDensity mol (n + 1) ρ) :
    ∃ ρ' v : R3 → ℝ, ρ' =ᵐ[volume] ρ ∧ Continuous ρ' ∧ (∀ x, 0 < ρ' x) ∧
      InClosableClass ℂ v ∧ Represents ℂ (n + 1) v ρ' ∧
      IsLocallyBounded (fun x => v x + mol.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ ∧
      ∀ v', InClosableClass ℂ v' → Represents ℂ (n + 1) v' ρ' →
        ∃ c : ℝ, v' =ᵐ[volume] fun x => v x + c := by
  sorry

end MolecularGround
