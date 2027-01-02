module

public import Mathlib

/-!
# The definitions in the main theorems

The definitions for the integer and real-mean results share the same configuration space.
The determinant construction includes proofs of normalization and antisymmetry.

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

def partialDeriv (i : ι) (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

structure IsTest (f : EuclideanSpace ℝ ι → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

def HasWeakGradient (f : EuclideanSpace ℝ ι → F) (g : ι → EuclideanSpace ℝ ι → F) : Prop :=
  ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → ∀ i,
    ∫ x, partialDeriv i η x • f x = -∫ x, η x • g i x

structure HasH1Gradient (f : EuclideanSpace ℝ ι → F) (g : ι → EuclideanSpace ℝ ι → F) :
    Prop where
  memLp : MemLp f 2 volume
  memLp_gradient : ∀ i, MemLp (g i) 2 volume
  weak : HasWeakGradient f g
end WeakDerivatives
/-! ## Potentials and their operators -/

abbrev R3 := EuclideanSpace ℝ (Fin 3)
section OneBody
variable {𝕜 : Type} [RCLike 𝕜]

def IsLocallyBounded (f : R3 → ℝ) : Prop :=
  ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → |f x| ≤ C

def potentialForm (v : R3 → ℝ) (f : R3 → 𝕜) : ℝ :=
  1 / 2 * (∫ x, ∑ i, ‖partialDeriv i f x‖ ^ 2) + ∫ x, v x * ‖f x‖ ^ 2

def TendstoL2 (f : ℕ → R3 → 𝕜) (g : R3 → 𝕜) : Prop :=
  Tendsto (fun k => eLpNorm (f k - g) 2 volume) atTop (𝓝 0)

def IsFormCauchy (v : R3 → ℝ) (f : ℕ → R3 → 𝕜) : Prop :=
  (∀ k, IsTest (f k)) ∧
    Tendsto (fun p : ℕ × ℕ => potentialForm v (f p.1 - f p.2)) atTop (𝓝 0)
variable (𝕜) in
structure InClosableClass (v : R3 → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrable v volume
  bddBelow : ∃ c : ℝ, ∀ f : R3 → 𝕜, IsTest f → -c * ∫ x, ‖f x‖ ^ 2 ≤ potentialForm v f
  closable : ∀ f : ℕ → R3 → 𝕜, IsFormCauchy v f → TendstoL2 f 0 →
    Tendsto (fun k => potentialForm v (f k)) atTop (𝓝 0)

def HasClosedFormValue (v : R3 → ℝ) (f : R3 → 𝕜) (E : ℝ) : Prop :=
  ∃ u : ℕ → R3 → 𝕜, IsFormCauchy v u ∧ TendstoL2 u f ∧
    Tendsto (fun k => potentialForm v (u k)) atTop (𝓝 E)
variable (𝕜) in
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

def HasDensity (ρ : R3 → ℝ) : Prop :=
  ∀ᵐ x, HasSum (fun i => γ.occupation i * ‖γ.orbital i x‖ ^ 2) (ρ x)

def HasKineticEnergy (T : ℝ) : Prop :=
  ∃ g : ℕ → Fin 3 → R3 → 𝕜,
    (∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i)) ∧
    HasSum (fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T

def HasEnergy (v : R3 → ℝ) (E : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ i, γ.occupation i ≠ 0 → HasClosedFormValue v (γ.orbital i) (e i)) ∧
    HasSum (fun i => γ.occupation i * e i) E

def IsGround (v : R3 → ℝ) : Prop :=
  ∃ E, γ.HasEnergy v E ∧ ∀ (γ' : DensityMatrix 𝕜 N) (E' : ℝ), γ'.HasEnergy v E' → E ≤ E'
end DensityMatrix
variable (𝕜) in
def Represents (N : ℕ) (v ρ : R3 → ℝ) : Prop :=
  ∃ γ : DensityMatrix 𝕜 N, γ.IsGround v ∧ γ.HasDensity ρ ∧ ∃ T, γ.HasKineticEnergy T
end OneBody
/-! ## Electrons in the field of fixed nuclei -/

structure Molecule where
  numNuclei : ℕ
  position : Fin numNuclei → R3
  charge : Fin numNuclei → ℝ
  position_injective : Function.Injective position
  charge_pos : ∀ a, 0 < charge a

def Molecule.potential (mol : Molecule) (x : R3) : ℝ :=
  ∑ a, mol.charge a / dist x (mol.position a)

abbrev Config (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

def pos {n : ℕ} (x : Config n) (j : Fin n) : R3 := WithLp.toLp 2 fun a => x (j, a)

def permute {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n) : Config n :=
  WithLp.toLp 2 fun q => x (π q.1, q.2)

abbrev Spins (n : ℕ) := Fin n → Fin 2

def Molecule.coulombEnergy (mol : Molecule) {n : ℕ} (x : Config n) : ℝ :=
  -(∑ j, mol.potential (pos x j)) +
    ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0

def IsAntisymmetric {n : ℕ} (ψ : Spins n → Config n → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (σ : Spins n),
    ∀ᵐ x, ψ (σ ∘ π) (permute π x) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ σ x

structure State (mol : Molecule) (n : ℕ) where
  ψ : Spins n → Config n → ℂ
  grad : Spins n → Fin n × Fin 3 → Config n → ℂ
  hasH1Gradient : ∀ σ, HasH1Gradient (ψ σ) (grad σ)
  antisymmetric : IsAntisymmetric ψ
  integrable_coulomb : ∀ σ, Integrable fun x => mol.coulombEnergy x * ‖ψ σ x‖ ^ 2
namespace State
variable {mol : Molecule} {n : ℕ} (s : State mol n)

def IsNormalized : Prop := ∑ σ, ∫ x, ‖s.ψ σ x‖ ^ 2 = 1

def energy : ℝ :=
  ∑ σ, ∫ x, (1 / 2 * ∑ q, ‖s.grad σ q x‖ ^ 2 + mol.coulombEnergy x * ‖s.ψ σ x‖ ^ 2)

def electronsIn (A : Set R3) : ℝ :=
  ∑ σ, ∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) * ‖s.ψ σ x‖ ^ 2
end State

def groundEnergy (mol : Molecule) (n : ℕ) : EReal :=
  ⨅ s : {s : State mol n // s.IsNormalized}, (s.1.energy : EReal)

def State.IsGround {mol : Molecule} {n : ℕ} (s : State mol n) : Prop :=
  s.IsNormalized ∧ (s.energy : EReal) = groundEnergy mol n

def IsGroundDensity (mol : Molecule) (n : ℕ) (ρ : R3 → ℝ) : Prop :=
  ∃ (w : ℕ → ℝ) (s : ℕ → State mol n),
    (∀ k, 0 ≤ w k) ∧ HasSum w 1 ∧ (∀ k, (s k).IsGround) ∧ Integrable ρ ∧
    ∀ A, MeasurableSet A → HasSum (fun k => w k * (s k).electronsIn A) (∫ x in A, ρ x)
end MolecularGround
open Equiv
open scoped NNReal ComplexConjugate InnerProductSpace
namespace MolecularGround.Fractional
/-! ## Real-mean one-body matrices -/
variable {𝕜 : Type} [RCLike 𝕜]

structure DensityMatrix (𝕜 : Type) [RCLike 𝕜] (N : ℝ) where
  orbital : ℕ → R3 → 𝕜
  occupation : ℕ → ℝ
  memLp : ∀ i, occupation i ≠ 0 → MemLp (orbital i) 2 volume
  orthonormal : ∀ i j, occupation i ≠ 0 → occupation j ≠ 0 →
    ∫ x, inner 𝕜 (orbital i x) (orbital j x) = if i = j then 1 else 0
  occupation_nonneg : ∀ i, 0 ≤ occupation i
  occupation_le_two : ∀ i, occupation i ≤ 2
  trace : HasSum occupation N
namespace DensityMatrix
variable {N : ℝ} (γ : DensityMatrix 𝕜 N)

def HasDensity (ρ : R3 → ℝ) : Prop :=
  ∀ᵐ x, HasSum (fun i => γ.occupation i * ‖γ.orbital i x‖ ^ 2) (ρ x)

def HasKineticEnergy (T : ℝ) : Prop :=
  ∃ g : ℕ → Fin 3 → R3 → 𝕜,
    (∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i)) ∧
    HasSum (fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T

def HasEnergy (v : R3 → ℝ) (E : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ i, γ.occupation i ≠ 0 → HasClosedFormValue v (γ.orbital i) (e i)) ∧
    HasSum (fun i => γ.occupation i * e i) E

def shiftedEnergy (v : R3 → ℝ) (shift : ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (γ.occupation i) *
    (⨅ e : {e : ℝ // HasClosedFormValue v (γ.orbital i) e},
      ENNReal.ofReal (e.1 + shift * ∫ x, ‖γ.orbital i x‖ ^ 2))

def IsGround (v : R3 → ℝ) : Prop :=
  ∃ E, γ.HasEnergy v E ∧ ∀ (η : DensityMatrix 𝕜 N) (E' : ℝ), η.HasEnergy v E' → E ≤ E'

def IsLeastKinetic (ρ : R3 → ℝ) (T : ℝ) : Prop :=
  γ.HasDensity ρ ∧ γ.HasKineticEnergy T ∧
    ∀ (η : DensityMatrix 𝕜 N) (U : ℝ), η.HasDensity ρ → η.HasKineticEnergy U → T ≤ U
end DensityMatrix

def Represents (N : ℝ) (v ρ : R3 → ℝ) : Prop :=
  ∃ γ : DensityMatrix ℂ N, γ.IsGround v ∧ γ.HasDensity ρ
/-! ## Normal Fock ensembles -/

def sectorNormSq {n : ℕ} (ψ : Spins n → Config n → ℂ) : ℝ :=
  ∑ σ, ∫ x, ‖ψ σ x‖ ^ 2

structure FockVector where
  wave : (n : ℕ) → Spins n → Config n → ℂ
  memLp : ∀ n σ, MemLp (wave n σ) 2 volume
  antisymmetric : ∀ n, IsAntisymmetric (wave n)
  normalized : HasSum (fun n => sectorNormSq (wave n)) 1

structure FockEnsemble where
  vector : ℕ → FockVector
  weight : ℕ → ℝ≥0
  normalized : HasSum (fun k => (weight k : ℝ)) 1
namespace FockEnsemble

def blockWeight (Γ : FockEnsemble) (n : ℕ) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n))

def HasMean (Γ : FockEnsemble) (N : ℝ) : Prop :=
  0 ≤ N ∧ (∑' n : ℕ, (n : ℝ≥0∞) * Γ.blockWeight n) = ENNReal.ofReal N

def particlesIn (Γ : FockEnsemble) (A : Set R3) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' n, ENNReal.ofReal
    (∑ σ, ∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) *
      ‖(Γ.vector k).wave n σ x‖ ^ 2)

def HasDensity (Γ : FockEnsemble) (ρ : R3 → ℝ) : Prop :=
  Integrable ρ ∧ (∀ᵐ x, 0 ≤ ρ x) ∧
    ∀ A, MeasurableSet A → Γ.particlesIn A = ENNReal.ofReal (∫ x in A, ρ x)
end FockEnsemble

def IsCoulombShift (mol : Molecule) (shift : ℝ) : Prop :=
  0 ≤ shift ∧ ∀ (n : ℕ) (s : State mol n),
    0 ≤ s.energy + shift * (n : ℝ) * sectorNormSq s.ψ

def sectorShiftedEnergy (mol : Molecule) (shift : ℝ) {n : ℕ}
    (ψ : Spins n → Config n → ℂ) : ℝ≥0∞ :=
  ⨅ s : {s : State mol n // ∀ σ, s.ψ σ =ᵐ[volume] ψ σ},
    ENNReal.ofReal (s.1.energy + shift * (n : ℝ) * sectorNormSq ψ)
namespace FockEnsemble

def shiftedEnergy (Γ : FockEnsemble) (mol : Molecule) (shift : ℝ) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' n,
    sectorShiftedEnergy mol shift ((Γ.vector k).wave n)

def HasEnergy (Γ : FockEnsemble) (mol : Molecule) (N E : ℝ) : Prop :=
  Γ.HasMean N ∧ ∃ shift, IsCoulombShift mol shift ∧
    0 ≤ E + shift * N ∧ Γ.shiftedEnergy mol shift = ENNReal.ofReal (E + shift * N)

def IsGround (Γ : FockEnsemble) (mol : Molecule) (N : ℝ) : Prop :=
  ∃ E, Γ.HasEnergy mol N E ∧
    ∀ (Γ' : FockEnsemble) (E' : ℝ), Γ'.HasEnergy mol N E' → E ≤ E'
end FockEnsemble

def totalCharge (mol : Molecule) : ℝ := ∑ a, mol.charge a

def integerEnergyEnvelope (mol : Molecule) (N : ℝ) : EReal :=
  ⨆ ℓ : {ℓ : ℝ × ℝ // ∀ n : ℕ,
      ((ℓ.1 + ℓ.2 * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n},
    ((ℓ.1.1 + ℓ.1.2 * N : ℝ) : EReal)

def HasBoundSupport (Γ : FockEnsemble) (mol : Molecule) : Prop :=
  {n | Γ.blockWeight n ≠ 0}.Finite ∧
    ∀ n : ℕ, Γ.blockWeight (n + 1) ≠ 0 →
      groundEnergy mol (n + 1) < groundEnergy mol n
/-! ## Stationarity and scalar representation -/

def IsFormEigenvector (v : R3 → ℝ) (u : R3 → ℂ) (ε : ℝ) : Prop :=
  HasClosedFormValue v u ε ∧ ∀ f : R3 → ℂ, IsTest f →
    ∃ plus minus : ℝ,
      HasClosedFormValue v (u + f) plus ∧ HasClosedFormValue v (u - f) minus ∧
        plus - minus = 4 * ε * ∫ x, (inner ℂ (u x) (f x)).re

structure HasStationaryDeterminantMixture {N : ℝ} (γ : DensityMatrix ℂ N)
    (v : R3 → ℝ) : Prop where
  witness : ∃ (S : ℕ → Finset (ℕ × Fin 2)) (p : ℕ → ℝ) (ε : ℕ → ℝ),
    (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧
    (∀ k, p k ≠ 0 → (S k).card = ⌊N⌋₊ ∨ (S k).card = ⌈N⌉₊) ∧
    (∀ i s, HasSum (fun k => if (i, s) ∈ S k then p k else 0) (γ.occupation i / 2)) ∧
    ∀ i, γ.occupation i ≠ 0 → IsFormEigenvector v (γ.orbital i) (ε i) ∧
      ε i ≤ 0 ∧ (γ.occupation i < 2 → ε i = 0)

def PhysicalAttainment (mol : Molecule) (N : ℝ) : Prop :=
  (∃ (Γ : FockEnsemble) (E : ℝ), Γ.IsGround mol N ∧ Γ.HasEnergy mol N E ∧
    (E : EReal) = integerEnergyEnvelope mol N) ∧
  ∀ Γ : FockEnsemble, Γ.IsGround mol N → HasBoundSupport Γ mol

def PhysicalRepresentation (mol : Molecule) (N : ℝ) (ρ : R3 → ℝ) : Prop :=
  ∃ (ρ' v : R3 → ℝ), ρ' =ᵐ[volume] ρ ∧ Continuous ρ' ∧ (∀ x, 0 < ρ' x) ∧
    InClosableClass ℂ v ∧
    (∃ η : DensityMatrix ℂ N, η.IsGround v ∧ η.HasDensity ρ' ∧
      HasStationaryDeterminantMixture η v) ∧
    IsLocallyBounded (fun x => v x + mol.potential x) ∧
    ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ ∧
    ∀ w, InClosableClass ℂ w → ∀ Y : DensityMatrix ℂ N, Y.HasDensity ρ' → Y.IsGround w →
      (∃ U, Y.HasKineticEnergy U) ∧ ∃ c : ℝ, w =ᵐ[volume] fun x => v x + c

def ValidFormShift (𝕜 : Type) [RCLike 𝕜] (v : R3 → ℝ) (s : ℝ) : Prop :=
  ∀ f : R3 → 𝕜, IsTest f → 0 ≤ potentialForm v f + s * ∫ x, ‖f x‖ ^ 2

def IsSectorTest {n : ℕ} (ψ : Spins n → Config n → ℂ) : Prop :=
  (∀ σ, IsTest (ψ σ)) ∧ IsAntisymmetric ψ

def noninteractingSectorCore {n : ℕ} (v : R3 → ℝ) (shift : ℝ)
    (ψ : Spins n → Config n → ℂ) : ℝ :=
  ∑ σ, ((1 / 2 : ℝ) * (∫ x, ∑ a, ‖partialDeriv a (ψ σ) x‖ ^ 2) +
    ∫ x, (∑ j, (v (pos x j) + shift)) * ‖ψ σ x‖ ^ 2)

def HasClosedNoninteractingSectorValue {n : ℕ} (v : R3 → ℝ) (shift : ℝ)
    (ψ : Spins n → Config n → ℂ) (E : ℝ) : Prop :=
  ∃ u : ℕ → Spins n → Config n → ℂ,
    (∀ k, IsSectorTest (u k)) ∧
    Tendsto (fun kl : ℕ × ℕ => noninteractingSectorCore v shift (u kl.1 - u kl.2)) atTop (𝓝 0) ∧
    (∀ σ, Tendsto (fun k => eLpNorm (u k σ - ψ σ) 2 volume) atTop (𝓝 0)) ∧
    Tendsto (fun k => noninteractingSectorCore v shift (u k)) atTop (𝓝 E)

def noninteractingSectorShiftedEnergy {n : ℕ} (v : R3 → ℝ) (shift : ℝ)
    (ψ : Spins n → Config n → ℂ) : ℝ≥0∞ :=
  ⨅ E : {E : ℝ // HasClosedNoninteractingSectorValue v shift ψ E}, ENNReal.ofReal E.1

def FockEnsemble.noninteractingShiftedEnergy (Γ : FockEnsemble) (v : R3 → ℝ)
    (shift : ℝ) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' n,
    noninteractingSectorShiftedEnergy v shift ((Γ.vector k).wave n)

def replacePos (x : Config n) (j : Fin n) (y : R3) : Config n :=
  WithLp.toLp 2 fun p => if p.1 = j then y p.2 else x p
namespace SlaterStationary

def HasTestAction (v : R3 → ℝ) (f h : R3 → ℂ) : Prop :=
  ∀ t : R3 → ℂ, IsTest t → ∃ P M : ℝ, HasClosedFormValue v (f + t) P ∧
    HasClosedFormValue v (f - t) M ∧ P - M = 4 * ∫ x, (inner ℂ (h x) (t x)).re
variable {n : ℕ}

def HasSlotAction (v : R3 → ℝ) (j : Fin n) (f g : Config n → ℂ) : Prop :=
  MemLp g 2 volume ∧ ∀ x : Config n, HasTestAction v
    (fun y => f (replacePos x j y)) (fun y => g (replacePos x j y))

def IsStationary (v : R3 → ℝ) (ψ : Spins n → Config n → ℂ) (E : ℝ) : Prop :=
  ∃ g : Fin n → Spins n → Config n → ℂ,
    (∀ j σ, HasSlotAction v j (ψ σ) (g j σ)) ∧
    ∀ σ x, (∑ j, g j σ x) = E • ψ σ x
end SlaterStationary
namespace FockEnsemble
variable {Γ : FockEnsemble}

structure Gradient (Γ : FockEnsemble) where
  D : ℕ → (n : ℕ) → Spins n → Fin n × Fin 3 → Config n → ℂ
  weak : ∀ k, Γ.weight k ≠ 0 → ∀ n σ, HasH1Gradient ((Γ.vector k).wave n σ) (D k n σ)
namespace Gradient

def directionalMass (G : Γ.Gradient) (a : Fin 3) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' n,
    ENNReal.ofReal (∑ j, ∑ σ, ∫ x, ‖G.D k n σ (j,a) x‖ ^ 2)
end Gradient
end FockEnsemble

def IsSectorFormEigenvector {n : ℕ} (v : R3 → ℝ) (s : ℝ)
    (ψ : Spins n → Config n → ℂ) (a : ℝ) : Prop :=
  HasClosedNoninteractingSectorValue v s ψ a ∧
  ∀ t : Spins n → Config n → ℂ, IsSectorTest t →
    ∃ P M, HasClosedNoninteractingSectorValue v s (ψ + t) P ∧
      HasClosedNoninteractingSectorValue v s (ψ - t) M ∧
      P - M = 4 * a * ∑ σ, ∫ x, (inner ℂ (ψ σ x) (t σ x)).re
end MolecularGround.Fractional
namespace MolecularGround
/-! ## Product coordinates for normalized determinants -/

def select {n k : ℕ} (e : Fin k → Fin n) (x : Config n) : Config k :=
  WithLp.toLp 2 fun q => x (e q.1, q.2)

abbrev Division (n m q : ℕ) := Fin m ⊕ Fin q ≃ Fin n
namespace Division
variable {n m q : ℕ} (e : Division n m q)

def leaving (x : Config n) : Config m := select (fun i => e (Sum.inl i)) x

def staying (x : Config n) : Config q := select (fun i => e (Sum.inr i)) x

def join (X : Config m) (y : Config q) : Config n :=
  WithLp.toLp 2 fun p => Sum.elim (fun i => X (i, p.2)) (fun i => y (i, p.2)) (e.symm p.1)
end Division
section ConfigurationProduct
variable {n : ℕ}

def posL (j : Fin n) : Config n →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pos x j
      map_add' := fun _ _ => by ext; simp [pos]
      map_smul' := fun _ _ => by ext; simp [pos] }

@[simp] lemma posL_apply (j : Fin n) (x : Config n) : posL j x = pos x j := rfl

lemma continuous_pos (j : Fin n) : Continuous fun x : Config n => pos x j := (posL j).continuous

lemma ext_pos {x y : Config n} (h : ∀ j, pos x j = pos y j) : x = y := by
  ext ⟨j, a⟩
  exact congrArg (fun p : R3 => p a) (h j)

lemma inner_eq_sum_pos (x y : Config n) : ⟪x, y⟫_ℝ = ∑ j, ⟪pos x j, pos y j⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl
namespace Division
variable {m q : ℕ} (e : Division n m q)

lemma pos_leaving (x : Config n) (i : Fin m) : pos (e.leaving x) i = pos x (e (Sum.inl i)) := rfl

lemma pos_staying (x : Config n) (i : Fin q) : pos (e.staying x) i = pos x (e (Sum.inr i)) := rfl

lemma pos_join_inl (X : Config m) (y : Config q) (i : Fin m) :
    pos (e.join X y) (e (Sum.inl i)) = pos X i := by
  ext a
  simp [pos, join]

lemma pos_join_inr (X : Config m) (y : Config q) (i : Fin q) :
    pos (e.join X y) (e (Sum.inr i)) = pos y i := by
  ext a
  simp [pos, join]

lemma leaving_join (X : Config m) (y : Config q) : e.leaving (e.join X y) = X :=
  ext_pos fun i => by rw [pos_leaving, pos_join_inl]

lemma staying_join (X : Config m) (y : Config q) : e.staying (e.join X y) = y :=
  ext_pos fun i => by rw [pos_staying, pos_join_inr]

lemma join_leaving_staying (x : Config n) : e.join (e.leaving x) (e.staying x) = x :=
  ext_pos fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective j
    · rw [pos_join_inl, pos_leaving]
    · rw [pos_join_inr, pos_staying]

lemma inner_eq (x y : Config n) :
    ⟪x, y⟫_ℝ = ⟪e.leaving x, e.leaving y⟫_ℝ + ⟪e.staying x, e.staying y⟫_ℝ := by
  rw [inner_eq_sum_pos, ← e.sum_comp, Fintype.sum_sum_type, inner_eq_sum_pos, inner_eq_sum_pos]
  rfl

lemma norm_sq_eq (x : Config n) : ‖x‖ ^ 2 = ‖e.leaving x‖ ^ 2 + ‖e.staying x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e.inner_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
end Division
end ConfigurationProduct
namespace Division
variable {n m q : ℕ} (e : Division n m q)

lemma join_add (X X' : Config m) (y y' : Config q) :
    e.join (X + X') (y + y') = e.join X y + e.join X' y' := by
  ext ⟨j, a⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i <;> simp [join]

lemma join_smul (r : ℝ) (X : Config m) (y : Config q) :
    e.join (r • X) (r • y) = r • e.join X y := by
  ext ⟨j, a⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i <;> simp [join]

def joinL : WithLp 2 (Config m × Config q) ≃ₗᵢ[ℝ] Config n where
  toFun p := e.join p.fst p.snd
  invFun x := WithLp.toLp 2 (e.leaving x, e.staying x)
  map_add' p p' := e.join_add _ _ _ _
  map_smul' r p := e.join_smul _ _ _
  left_inv p := by
    simp only [leaving_join, staying_join]
    rfl
  right_inv x := e.join_leaving_staying x
  norm_map' p := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖e.join p.fst p.snd‖ ^ 2 = _
    rw [e.norm_sq_eq, leaving_join, staying_join]

lemma measurePreserving_join :
    MeasurePreserving fun p : Config m × Config q => e.join p.1 p.2 :=
  e.joinL.measurePreserving.comp (WithLp.volume_preserving_toLp (Config m) (Config q))
end Division

def oneCoord : Fin 3 ≃ Fin 1 × Fin 3 where
  toFun i := (0,i)
  invFun i := i.2
  left_inv i := rfl
  right_inv i := by rcases i with ⟨a,i⟩; exact Prod.ext (Subsingleton.elim (0 : Fin 1) a) rfl

abbrev oneConfig : R3 ≃ₗᵢ[ℝ] Config 1 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ oneCoord

lemma pos_oneConfig (x : R3) (j : Fin 1) : pos (oneConfig x) j = x := by
  ext a
  have hj : j = 0 := Subsingleton.elim _ _
  simp [pos,oneConfig,oneCoord,hj,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft'_apply]
end MolecularGround
namespace MolecularGround.Fractional
/-! ## Slater determinants and their normal ensembles -/
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

lemma measurableEmbedding_pos (n : ℕ) : MeasurableEmbedding (@pos n) :=
  (continuous_pi continuous_pos).measurableEmbedding fun _ _ h => ext_pos (congrFun h)

lemma measurePreserving_pos (n : ℕ) : MeasurePreserving (@pos n) := by
  induction n with
  | zero =>
    refine ⟨(measurableEmbedding_pos 0).measurable, ?_⟩
    rw [volume_euclideanSpace_eq_dirac, Measure.map_dirac,
      Measure.volume_pi_eq_dirac (pos (0 : Config 0))]
  | succ n ih =>
    let e : Division (n + 1) 1 n := (Equiv.sumComm _ _).trans finSumFinEquiv
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => R3) (Fin.last n)
    have hs : MeasurePreserving split :=
      volume_preserving_piFinSuccAbove _ _
    have h : pos ∘ (fun p : Config 1 × Config n => e.join p.1 p.2) =
        split.symm ∘ Prod.map oneConfig.symm (@pos n) := by
      funext p
      apply split.injective
      rw [Function.comp_apply, Function.comp_apply, split.apply_symm_apply]
      apply Prod.ext
      · change pos (e.join p.1 p.2) (e (.inl 0)) = oneConfig.symm p.1
        rw [e.pos_join_inl]
        exact (congrArg (fun x => pos x 0) (oneConfig.apply_symm_apply p.1)).symm.trans
          (pos_oneConfig _ _)
      · funext j
        change pos (e.join p.1 p.2) ((Fin.last n).succAbove j) = pos p.2 j
        rw [Fin.succAbove_last]
        exact e.pos_join_inr _ _ j
    have hm := (measurableEmbedding_pos (n+1)).measurable
    refine ⟨hm, ?_⟩
    rw [← e.measurePreserving_join.map_eq, Measure.map_map hm e.measurePreserving_join.measurable, h]
    exact (hs.symm.comp (oneConfig.symm.measurePreserving.prod ih)).map_eq

lemma integrable_pos_prod {f : Fin n → R3 → 𝕜} (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Config n => ∏ i, f i (pos x i)) :=
  (measurePreserving_pos n).integrable_comp_of_integrable (Integrable.fintype_prod hf)

lemma integral_pos_prod (f : Fin n → R3 → 𝕜) :
    (∫ x : Config n, ∏ i, f i (pos x i)) = ∏ i, ∫ y, f i y :=
  ((measurePreserving_pos n).integral_comp (measurableEmbedding_pos n)
    (fun y => ∏ i, f i (y i))).trans (integral_fintype_prod_volume_eq_prod f)

lemma sum_integral_spin_prod (f : Fin n → Fin 2 → R3 → 𝕜) :
    (∑ σ : Spins n, ∫ x : Config n, ∏ i, f i (σ i) (pos x i)) =
      ∏ i, ∑ s, ∫ y, f i s y := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun σ _ => integral_pos_prod (fun i => f i (σ i))

lemma memLp_pos_prod {f : Fin n → R3 → 𝕜} (hf : ∀ i, MemLp (f i) 2 volume) :
    MemLp (fun x : Config n => ∏ i, f i (pos x i)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : Config n => ∏ i, f i (pos x i)) volume := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun i _ => ?_
    exact (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure R3)) i).comp
        (measurePreserving_pos n).quasiMeasurePreserving)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hp (u : Fin n → ℝ) : (∏ i, u i) ^ 2 = ∏ i, u i ^ 2 := (Finset.prod_pow _ _ _).symm
  simp_rw [norm_prod, hp]
  exact integrable_pos_prod (f := fun i y => ‖f i y‖ ^ 2) (fun i => (memLp_two_iff_integrable_sq_norm (hf i).aestronglyMeasurable).1 (hf i))

structure SlaterFamily (n : ℕ) where
  orbital : Fin n → Fin 2 → R3 → ℂ
  memLp : ∀ i s, MemLp (orbital i s) 2 volume
  orthonormal : ∀ i j, (∑ s, ∫ y, inner ℂ (orbital i s y) (orbital j s y)) =
    if i = j then 1 else 0
namespace SlaterFamily
variable {n : ℕ}

def ofOccupied {N : ℝ} (Y : DensityMatrix ℂ N) (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, Y.occupation (l i).1 ≠ 0) : SlaterFamily n where
  orbital i s y := if s = (l i).2 then Y.orbital (l i).1 y else 0
  memLp i s := by
    by_cases hs : s = (l i).2
    · simpa [hs] using Y.memLp _ (h i)
    · simp [hs]
  orthonormal i j := by
    rw [Fintype.sum_eq_single (l i).2]
    · by_cases hs : (l i).2 = (l j).2
      · simp only [ite_eq_left hs, ↓reduceIte, Y.orthonormal _ _ (h i) (h j)]
        simp only [show (l i).1 = (l j).1 ↔ i = j from
          ⟨fun he => l.injective (Prod.ext he hs), fun he => by rw [he]⟩]
      · have hij : i ≠ j := fun he => hs (by rw [he])
        simp [hs, hij]
    · intro s hs
      simp [hs]
variable (F : SlaterFamily n)

def term (π : Perm (Fin n)) (σ : Spins n) (x : Config n) : ℂ :=
  ∏ j, F.orbital (π j) (σ j) (pos x j)

def wave (σ : Spins n) (x : Config n) : ℂ :=
  (Real.sqrt n.factorial : ℂ)⁻¹ *
    Matrix.det (Matrix.of fun i j => F.orbital i (σ j) (pos x j))

def coeff (π : Perm (Fin n)) : ℂ :=
  (Real.sqrt n.factorial : ℂ)⁻¹ * ((Perm.sign π : ℤ) : ℂ)

lemma wave_eq_sum (σ : Spins n) (x : Config n) :
    F.wave σ x = ∑ π, coeff π * F.term π σ x := by
  simp only [wave, Matrix.det_apply', Matrix.of_apply, Finset.mul_sum, coeff, term, mul_assoc]

lemma memLp_term (π : Perm (Fin n)) (σ : Spins n) : MemLp (F.term π σ) 2 volume :=
  memLp_pos_prod (f := fun j => F.orbital (π j) (σ j)) fun _ => F.memLp _ _

lemma memLp_wave (σ : Spins n) : MemLp (F.wave σ) 2 volume := by
  rw [show F.wave σ = _ from funext (F.wave_eq_sum σ)]
  exact memLp_finsetSum _ fun π _ => (F.memLp_term π σ).const_mul _

lemma antisymmetric : IsAntisymmetric F.wave := by
  intro π σ
  refine ae_of_all _ fun x => ?_
  let M := Matrix.of fun i j => F.orbital i (σ j) (pos x j)
  change _ * (M.submatrix id π).det = _ * (_ * M.det)
  rw [Matrix.det_permute']
  ring

lemma inner_term (π τ : Perm (Fin n)) (σ : Spins n) (x : Config n) :
    inner ℂ (F.term π σ x) (F.term τ σ x) =
      ∏ j, inner ℂ (F.orbital (π j) (σ j) (pos x j)) (F.orbital (τ j) (σ j) (pos x j)) := by
  simp only [term, RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]

lemma orthonormal_term (π τ : Perm (Fin n)) :
    (∑ σ, ∫ x, inner ℂ (F.term π σ x) (F.term τ σ x)) = if π = τ then 1 else 0 := by
  simp_rw [inner_term]
  rw [sum_integral_spin_prod (fun j s y => inner ℂ (F.orbital (π j) s y) (F.orbital (τ j) s y))]
  simp_rw [F.orthonormal]
  split
  · subst τ
    simp
  · rename_i h
    obtain ⟨j, hj⟩ := not_forall.mp (mt Equiv.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

lemma integrable_inner_term (π τ : Perm (Fin n)) (σ : Spins n) :
    Integrable (fun x => inner ℂ (F.term π σ x) (F.term τ σ x)) := by
  have hp := F.memLp_term π σ
  have ht := F.memLp_term τ σ
  refine (L2.integrable_inner (𝕜 := ℂ) (hp.toLp _) (ht.toLp _)).congr ?_
  filter_upwards [hp.coeFn_toLp, ht.coeFn_toLp] with x hx hy
  rw [hx, hy]

lemma coeff_mul_conj (π : Perm (Fin n)) : coeff π * conj (coeff π) = (n.factorial : ℂ)⁻¹ := by
  have h : ((Perm.sign π : ℤ) : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
    simp
  have hs : (Real.sqrt n.factorial : ℂ) ^ 2 = n.factorial := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n.factorial)
  simp only [coeff, map_mul, map_inv₀, Complex.conj_ofReal, map_intCast]
  rw [← sq, mul_pow, inv_pow, hs, h, mul_one]

lemma expectation_of_diagonal (w : Config n → ℝ) (c : ℝ)
    (hi : ∀ π τ σ, Integrable fun x => (w x : ℂ) * inner ℂ (F.term π σ x) (F.term τ σ x))
    (hd : ∀ π τ, (∑ σ, ∫ x, (w x : ℂ) * inner ℂ (F.term π σ x) (F.term τ σ x)) =
      if π = τ then (c : ℂ) else 0) :
    (∑ σ, ∫ x, w x * ‖F.wave σ x‖ ^ 2) = c := by
  let b (π τ : Perm (Fin n)) (σ : Spins n) (x : Config n) :=
    (coeff τ * conj (coeff π)) * ((w x : ℂ) * inner ℂ (F.term π σ x) (F.term τ σ x))
  have hb (π τ σ) : Integrable (b π τ σ) := (hi π τ σ).const_mul _
  have h (σ : Spins n) (x : Config n) :
      ((w x * ‖F.wave σ x‖ ^ 2 : ℝ) : ℂ) = ∑ π, ∑ τ, b π τ σ x := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← show inner ℂ (F.wave σ x) (F.wave σ x) = (‖F.wave σ x‖ : ℂ) ^ 2 from inner_self_eq_norm_sq_to_K _,
      wave_eq_sum, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [b, RCLike.inner_apply, map_mul]
    ring
  have hσ (σ : Spins n) :
      ((∫ x, w x * ‖F.wave σ x‖ ^ 2 : ℝ) : ℂ) = ∑ π, ∑ τ, ∫ x, b π τ σ x := by
    rw [← integral_complex_ofReal]
    simp_rw [h]
    rw [integral_finsetSum _ fun π _ => integrable_finsetSum _ fun τ _ => hb π τ σ]
    exact Finset.sum_congr rfl fun π _ => integral_finsetSum _ fun τ _ => hb π τ σ
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [hσ]
  rw [Finset.sum_comm]
  have hp (π : Perm (Fin n)) :
      (∑ σ, ∑ τ, ∫ x, b π τ σ x) = (n.factorial : ℂ)⁻¹ * c := by
    rw [Finset.sum_comm]
    have hm (u : Spins n → ℂ) (z : ℂ) : (∑ σ, z * u σ) = z * ∑ σ, u σ :=
      (Finset.mul_sum _ _ _).symm
    simp only [b, integral_const_mul, hm, hd]
    rw [Fintype.sum_eq_single π]
    · simp [coeff_mul_conj]
    · intro τ ht
      simp [Ne.symm ht]
  simp_rw [hp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

lemma normalized : sectorNormSq F.wave = 1 := by
  simpa [sectorNormSq] using F.expectation_of_diagonal (fun _ => 1) 1
    (fun π τ σ => by simpa using F.integrable_inner_term π τ σ)
    (fun π τ => by simpa using F.orthonormal_term π τ)
end SlaterFamily
namespace SlaterFamily
variable {n : ℕ} (F : SlaterFamily n)

def singleWave (m : ℕ) : Spins m → Config m → ℂ :=
  if h : n = m then h ▸ F.wave else 0

lemma singleWave_norm (m : ℕ) :
    sectorNormSq (F.singleWave m) = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst m
    simpa [singleWave] using F.normalized
  · simp [singleWave, h, Ne.symm h, sectorNormSq]

def vector : FockVector where
  wave := F.singleWave
  memLp m σ := by
    by_cases h : n = m
    · subst m
      simpa [singleWave] using F.memLp_wave σ
    · simp [singleWave, h]
  antisymmetric m := by
    by_cases h : n = m
    · subst m
      simpa [singleWave] using F.antisymmetric
    · intro π σ
      exact ae_of_all _ fun x => by simp [singleWave, h]
  normalized := (hasSum_ite_eq n (1 : ℝ)).congr_fun fun m => F.singleWave_norm m

def vacuum : SlaterFamily 0 where
  orbital := Fin.elim0
  memLp i := Fin.elim0 i
  orthonormal i := Fin.elim0 i
end SlaterFamily
variable {N : ℝ}

structure SlaterLaw (Y : DensityMatrix ℂ N) where
  S : ℕ → Finset (ℕ × Fin 2)
  p : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ p k
  total : HasSum p 1
  count : ∀ k, p k ≠ 0 → (S k).card = ⌊N⌋₊ ∨ (S k).card = ⌈N⌉₊
  marginal : ∀ i s, HasSum (fun k => if (i,s) ∈ S k then p k else 0) (Y.occupation i / 2)
namespace SlaterLaw
variable {Y : DensityMatrix ℂ N} (L : SlaterLaw Y)

def labels (k : ℕ) : Fin (L.S k).card ↪ ℕ × Fin 2 :=
  (L.S k).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

lemma labels_sum {M : Type} [AddCommMonoid M] (k : ℕ) (f : ℕ × Fin 2 → M) :
    ∑ i, f (L.labels k i) = ∑ a ∈ L.S k, f a :=
  ((L.S k).equivFin.symm.sum_comp (fun a => f a.val)).trans (Finset.sum_coe_sort _ f)

lemma occupied (k : ℕ) (hk : L.p k ≠ 0) (i : Fin (L.S k).card) :
    Y.occupation (L.labels k i).1 ≠ 0 := by
  have hm : L.labels k i ∈ L.S k := ((L.S k).equivFin.symm i).property
  have h := le_hasSum (L.marginal (L.labels k i).1 (L.labels k i).2) k
    (fun j _ => by split <;> [exact L.nonneg j; exact le_rfl])
  rw [Prod.mk.eta, ite_eq_left hm] at h
  intro he
  rw [he, zero_div] at h
  exact hk (le_antisymm h (L.nonneg k))

def family (k : ℕ) (hk : L.p k ≠ 0) : SlaterFamily (L.S k).card :=
  SlaterFamily.ofOccupied Y (L.labels k) (L.occupied k hk)

def ensemble : FockEnsemble where
  vector k := if h : L.p k ≠ 0 then (L.family k h).vector else SlaterFamily.vacuum.vector
  weight k := ⟨L.p k, L.nonneg k⟩
  normalized := L.total
end SlaterLaw

def NormalFockStationaryTarget (mol : Molecule) (N : ℝ) (ρ : R3 → ℝ) : Prop :=
    ∃ (r v : R3 → ℝ) (Y : DensityMatrix ℂ N) (L : SlaterLaw Y) (ε : ℕ → ℝ) (E : ℝ),
      r =ᵐ[volume] ρ ∧ Continuous r ∧ (∀ x, 0 < r x) ∧ InClosableClass ℂ v ∧
      Y.IsGround v ∧ Y.HasDensity r ∧ Y.HasEnergy v E ∧ HasStationaryDeterminantMixture Y v ∧
      IsLocallyBounded (fun x => v x + mol.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ ∧
      L.ensemble.HasMean N ∧ L.ensemble.HasDensity ρ ∧
      (∀ i, Y.occupation i ≠ 0 → IsFormEigenvector v (Y.orbital i) (ε i) ∧
        ε i ≤ 0 ∧ (Y.occupation i < 2 → ε i = 0)) ∧
      (∀ k, L.p k ≠ 0 →
        let ψ := (L.ensemble.vector k).wave (L.S k).card
        sectorNormSq ψ = 1 ∧ SlaterStationary.IsStationary v ψ (∑ b ∈ L.S k, ε b.1) ∧
        ∀ s : ℝ, ValidFormShift ℂ v s → IsSectorFormEigenvector v s ψ (∑ b ∈ L.S k, (ε b.1 + s))) ∧
      (∀ s : ℝ, ValidFormShift ℂ v s →
        L.ensemble.noninteractingShiftedEnergy v s = ENNReal.ofReal (E + s * N) ∧
        ∀ Δ : FockEnsemble, Δ.HasMean N →
          L.ensemble.noninteractingShiftedEnergy v s ≤ Δ.noninteractingShiftedEnergy v s) ∧
      (∃ T : ℝ, 0 ≤ T ∧ ∃ G : L.ensemble.Gradient,
        ∑ a, G.directionalMass a = ENNReal.ofReal (2 * T)) ∧
      ∀ (w : R3 → ℝ) (s : ℝ), InClosableClass ℂ w → ValidFormShift ℂ w s →
        ∀ Γ : FockEnsemble, Γ.HasMean N → Γ.HasDensity ρ →
          (∀ Δ : FockEnsemble, Δ.HasMean N →
            Γ.noninteractingShiftedEnergy w s ≤ Δ.noninteractingShiftedEnergy w s) →
          (∃ T : ℝ, 0 ≤ T ∧ ∃ G : Γ.Gradient, ∑ a, G.directionalMass a = ENNReal.ofReal (2 * T)) ∧
          ∃ c : ℝ, w =ᵐ[volume] fun x => v x + c
/-! ## Potential classes and the equilateral trimer -/

def InInfinitesimalClass (v : R3 → ℝ) : Prop :=
  AEStronglyMeasurable v volume ∧
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (f : R3 → ℂ) (g : Fin 3 → R3 → ℂ),
    HasH1Gradient f g →
      Integrable (fun x => |v x| * ‖f x‖ ^ 2) ∧
        (∫ x, |v x| * ‖f x‖ ^ 2) ≤
          ε * (∫ x, ∑ a, ‖g a x‖ ^ 2) + C * (∫ x, ‖f x‖ ^ 2)

def InGlobalKatoClass (v : R3 → ℝ) : Prop :=
  AEStronglyMeasurable v volume ∧
    Tendsto (fun δ : ℝ => ⨆ a : R3,
      ∫⁻ x in Metric.ball a δ, ENNReal.ofReal (|v x| / dist a x))
      (𝓝[>] 0) (𝓝 0)

def InLiebClass (v : R3 → ℝ) : Prop :=
  ∃ w z : R3 → ℝ, MemLp w (3 / 2 : ℝ≥0∞) volume ∧ MemLp z ∞ volume ∧
    v =ᵐ[volume] w + z

structure EquilateralTrimer (D : ℝ) where
  position : Fin 3 → R3
  injective : Function.Injective position
  equilateral : ∀ i j, i ≠ j → dist (position i) (position j) = D
namespace EquilateralTrimer
variable {D : ℝ} (g : EquilateralTrimer D)

def molecule : Molecule where
  numNuclei := 3
  position := g.position
  charge := fun _ => 1
  position_injective := g.injective
  charge_pos := fun _ => by norm_num

def reflect (x : R3) : R3 :=
  let axis := g.position 2 - g.position 1
  x - (2 * inner ℝ (x - g.position 1) axis / ‖axis‖ ^ 2 - 1) • axis

def reflectConfig {n : ℕ} (x : Config n) : Config n :=
  WithLp.toLp 2 fun a => g.reflect (pos x a.1) a.2

def IsNeutralMember (s : State g.molecule 3) : Prop :=
  s.IsGround ∧ (∀ σ, ∀ᵐ x, (s.ψ σ x).im = 0) ∧
    (∀ σ, ∀ᵐ x, s.ψ σ (g.reflectConfig x) = s.ψ σ x) ∧
    (∀ σ, (Finset.univ.filter fun i => σ i = 0).card ≠ 2 → s.ψ σ =ᵐ[volume] 0)

def IsIonSinglet (s : State g.molecule 2) : Prop :=
  s.IsGround ∧
    (∀ σ : Spins 2, σ 0 = σ 1 → s.ψ σ =ᵐ[volume] 0) ∧
    (s.ψ ![0, 1] =ᵐ[volume] fun x => -s.ψ ![1, 0] x)
end EquilateralTrimer

def StateHasDensity {mol : Molecule} {n : ℕ} (s : State mol n) (ρ : R3 → ℝ) : Prop :=
  Integrable ρ ∧ ∀ A, MeasurableSet A → s.electronsIn A = ∫ x in A, ρ x

def FockVector.IsSectorState (Ψ : FockVector) {mol : Molecule} {n : ℕ}
    (s : State mol n) : Prop :=
  (∀ σ, Ψ.wave n σ =ᵐ[volume] s.ψ σ) ∧
    ∀ m, m ≠ n → ∀ σ, Ψ.wave m σ =ᵐ[volume] 0

def FockEnsemble.IsTrimerMixture (Γ : FockEnsemble) {mol : Molecule}
    (neutral : State mol 3) (ion : State mol 2) (t : ℝ) : Prop :=
  (Γ.vector 0).IsSectorState ion ∧ (Γ.vector 1).IsSectorState neutral ∧
    ∀ k : ℕ, (Γ.weight k : ℝ) = if k = 0 then t else if k = 1 then 1 - t else 0

def UniformTrimerObstruction : Prop :=
  ∃ D₀ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
    ∀ (D : ℝ), D₀ < D → ∀ g : EquilateralTrimer D,
      ∃ (neutral : State g.molecule 3) (ion : State g.molecule 2)
        (ρ₃ ρ₂ : R3 → ℝ),
        g.IsNeutralMember neutral ∧ g.IsIonSinglet ion ∧
        StateHasDensity neutral ρ₃ ∧ StateHasDensity ion ρ₂ ∧
        ∀ t : ℝ, 0 < t → t < t₀ →
          ∃ Γ : FockEnsemble,
            Γ.IsTrimerMixture neutral ion t ∧ Γ.IsGround g.molecule (3 - t) ∧
            Γ.HasDensity (fun x => (1 - t) * ρ₃ x + t * ρ₂ x) ∧
            (∀ n : ℕ, Γ.blockWeight n =
              if n = 2 then ENNReal.ofReal t else if n = 3 then ENNReal.ofReal (1 - t) else 0) ∧
            ∀ v : R3 → ℝ, Represents (3 - t) v (fun x => (1 - t) * ρ₃ x + t * ρ₂ x) →
              ¬ InInfinitesimalClass v ∧ ¬ InGlobalKatoClass v ∧ ¬ InLiebClass v
/-! ## Main propositions -/

def PhysicalRealMeanAttainment : Prop :=
  ∀ (mol : Molecule) (N : ℝ), 0 < N → N ≤ totalCharge mol →
    PhysicalAttainment mol N

def PhysicalRealMeanRepresentation : Prop :=
  ∀ (mol : Molecule) (N : ℝ), 0 < N → N ≤ totalCharge mol →
    ∀ (Γ : FockEnsemble) (ρ : R3 → ℝ),
      Γ.IsGround mol N → Γ.HasDensity ρ → NormalFockStationaryTarget mol N ρ

def SharpUniformTrimerClass : Prop :=
  UniformTrimerObstruction
end MolecularGround.Fractional
/-! ## The integer theorems -/
open scoped Laplacian
namespace MolecularGround

/-- `g` is the Laplacian of `ρ` in the sense of distributions. -/
structure IsWeakLaplacian (ρ g : R3 → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrable g volume
  weak : ∀ η : R3 → ℝ, IsTest η → ∫ x, ρ x * Δ η x = ∫ x, g x * η x
/-- The properties of a density of `N` electrons that the potential half uses, apart from strict
positivity. -/
structure IsRegularDensity (mol : Molecule) (N : ℕ) (ρ : R3 → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ
  integral : ∫ x, ρ x = N
  locallyLipschitz : LocallyLipschitz ρ
  sqrt_memH1 : ∃ g, HasH1Gradient (fun x => √(ρ x)) g
  laplacian : ∃ g, IsWeakLaplacian ρ g ∧ IsLocallyBounded fun x => g x + 4 * mol.potential x * ρ x
  smooth : ContDiffOn ℝ ∞ ρ (Set.range mol.position)ᶜ
/-- Every everywhere-positive regular density of at least one electron has a Kohn–Sham
potential in `𝒞₂`, with the stated cusp regularity and uniqueness up to an additive constant.
This result is independent of the interacting ground-state and binding hypotheses. -/
theorem positive_regular_density_representation (mol : Molecule) (N : ℕ) (hN : 1 ≤ N)
    (ρ : R3 → ℝ) (hρ : IsRegularDensity mol N ρ) (hpos : ∀ x, 0 < ρ x) :
    ∃ v : R3 → ℝ, InClosableClass ℂ v ∧ Represents ℂ N v ρ ∧
      IsLocallyBounded (fun x => v x + mol.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ ∧
      ∀ v', InClosableClass ℂ v' → Represents ℂ N v' ρ →
        ∃ c : ℝ, v' =ᵐ[volume] fun x => v x + c := by
  sorry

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
/-! ## Real means and the equilateral trimer -/
namespace MolecularGround.Fractional

theorem physicalRealMeanAttainment : PhysicalRealMeanAttainment := by
  sorry

theorem physicalRealMeanRepresentation : PhysicalRealMeanRepresentation := by
  sorry

theorem sharpUniformTrimerClass : SharpUniformTrimerClass := by
  sorry
/-- A strict energy drop at some count at or above the mean gives physical attainment
and a stationary normal representation of every supplied minimizing density. -/
theorem physicalRealMeanOfStrictCount (mol : Molecule) (N : ℝ)
    (hN : 0 < N)
    (hdrop : ∃ r : ℕ, ⌈N⌉₊ ≤ r ∧ groundEnergy mol r < groundEnergy mol (r - 1)) :
    PhysicalAttainment mol N ∧
      ∀ (Γ : FockEnsemble) (ρ : R3 → ℝ),
        Γ.IsGround mol N → Γ.HasDensity ρ → NormalFockStationaryTarget mol N ρ := by
  sorry
/-- With no strict energy drop at any count at or above the mean, the integer
energy floor determines the fixed-mean infimum and the threshold attainment criterion. -/
theorem physicalRealMeanPlateau (mol : Molecule) (N : ℝ) (hN : 0 < N)
    (hflat : ¬ ∃ q : ℕ, ⌈N⌉₊ ≤ q ∧ groundEnergy mol q < groundEnergy mol (q - 1)) :
    integerEnergyEnvelope mol N = (⨅ n, groundEnergy mol n) ∧
    (⨅ e : {e : ℝ // ∃ Γ : FockEnsemble, Γ.HasEnergy mol N e}, (e.val : EReal)) =
      integerEnergyEnvelope mol N ∧
    ((∃ Γ : FockEnsemble, Γ.IsGround mol N) ↔
      ∃ n : ℕ, ⌈N⌉₊ ≤ n ∧ ∃ r : State mol n, r.IsGround) ∧
    ∀ Γ : FockEnsemble, Γ.IsGround mol N → ∃ n : ℕ, ⌈N⌉₊ ≤ n ∧ Γ.blockWeight n ≠ 0 ∧
      groundEnergy mol n = groundEnergy mol (n - 1) ∧ ∃ r : State mol n, r.IsGround := by
  sorry
end MolecularGround.Fractional
