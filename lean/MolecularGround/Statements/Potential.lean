module

public import MolecularGround.Statements.Density

/-!
# The potential half: from a positive regular density to its potential

Every positive regular density of `N ≥ 1` electrons has a potential in `𝒞₂`, unique up to a
constant. Nothing here refers to the interacting electrons. The nuclei enter only through the
singularities of `Δρ`. All functions are real. `RealMatricesSuffice` connects them to complex
density matrices.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-- A bounded function `u` with weak gradient `g` and `∫ ρ |∇u|² < ∞`. The densities `ρ (1 + u)`
with such `u` are the variations of `ρ`. -/
structure IsRelativeVariation (ρ u : R3 → ℝ) (g : Fin 3 → R3 → ℝ) : Prop where
  bounded : MemLp u ∞ volume
  locallyIntegrable : ∀ a, LocallyIntegrable (g a) volume
  weak : HasWeakGradient u g
  integrable : ∀ a, Integrable fun x => ρ x * g a x ^ 2

/-- The size `‖u‖_∞ + ‖√ρ ∇u‖₂` of a variation. -/
def variationSize (ρ u : R3 → ℝ) (g : Fin 3 → R3 → ℝ) : ℝ :=
  (eLpNorm u ∞ volume).toReal + √(∫ x, ρ x * ∑ a, g a x ^ 2)

/-- **Tangent functional.** At a continuous positive density with `√ρ ∈ H¹` the least kinetic energy
is attained, and it has a bounded linear functional below it that touches it at `ρ`. The
functional vanishes on constants. -/
def TangentFunctional : Prop :=
  ∀ (N : ℕ) (ρ : R3 → ℝ), 1 ≤ N → Continuous ρ → (∀ x, 0 < ρ x) → Integrable ρ → ∫ x, ρ x = N →
    (∃ g, HasH1Gradient (fun x => √(ρ x)) g) →
    ∃ (γ : DensityMatrix ℝ N) (T : ℝ) (ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ),
      γ.HasDensity ρ ∧ γ.HasKineticEnergy T ∧ ℓ (fun _ => 1) = 0 ∧
      (∃ C, ∀ u g, IsRelativeVariation ρ u g → |ℓ u| ≤ C * variationSize ρ u g) ∧
      ∀ u g, IsRelativeVariation ρ u g → ∫ x, ρ x * u x = 0 → (∀ᵐ x, -1 ≤ u x) →
        ∀ (γ' : DensityMatrix ℝ N) (T' : ℝ), γ'.HasDensity (fun x => ρ x * (1 + u x)) →
          γ'.HasKineticEnergy T' → T + ℓ u ≤ T'

/-- `γ'` is the same matrix as `γ`, written with other orthonormal orbitals in the space of
occupation two. `F` is the set of the orbitals with occupation two. -/
def DensityMatrix.IsRotation {N : ℕ} (γ γ' : DensityMatrix ℝ N) (F : Finset ℕ) : Prop :=
  (∀ i, i ∈ F ↔ γ.occupation i = 2) ∧ γ'.occupation = γ.occupation ∧
    (∀ i ∉ F, γ'.orbital i = γ.orbital i) ∧
    ∃ U : Matrix F F ℝ, U * U.transpose = 1 ∧
      ∀ i : F, γ'.orbital i = ∑ j : F, U i j • γ.orbital j

/-- **Finite rank variations.** Let `q` be a symmetric form on a space `𝒟` of functions that
contains the occupied orbitals of `γ`. If every change of `γ` of finite rank with vectors in `𝒟`
that keeps the trace and the bounds `0 ≤ γ ≤ 2` does not lower the trace of `q`, then, after a
rotation in the space of occupation two, the occupied orbitals satisfy an eigenvalue equation for
`q`, and `q` has the corresponding lower bound. -/
def FiniteRankVariations : Prop :=
  ∀ (N : ℕ) (γ : DensityMatrix ℝ N) (𝒟 : Submodule ℝ (R3 → ℝ))
    (q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ),
    1 ≤ N → (∀ a ∈ 𝒟, MemLp a 2 volume) → (∀ i, γ.occupation i ≠ 0 → γ.orbital i ∈ 𝒟) →
    (∀ a ∈ 𝒟, ∀ b ∈ 𝒟, q a b = q b a) →
    (∀ (m : ℕ) (a b : Fin m → R3 → ℝ), (∀ k, a k ∈ 𝒟 ∧ b k ∈ 𝒟) → ∑ k, ∫ x, a k x * b k x = 0 →
      (∀ f : R3 → ℝ, MemLp f 2 volume →
        ∑' i, γ.occupation i * (∫ x, γ.orbital i x * f x) ^ 2 +
          2 * ∑ k, (∫ x, a k x * f x) * ∫ x, b k x * f x ∈ Set.Icc 0 (2 * ∫ x, f x ^ 2)) →
      0 ≤ ∑ k, q (a k) (b k)) →
    ∃ (γ' : DensityMatrix ℝ N) (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ),
      γ.IsRotation γ' F ∧
      (∀ i, γ.occupation i ≠ 0 → ε i ≤ μ ∧ (i ∉ F → ε i = μ)) ∧
      (∀ i, γ.occupation i ≠ 0 → ∀ a ∈ 𝒟, q a (γ'.orbital i) = ε i * ∫ x, a x * γ'.orbital i x) ∧
      ∀ a ∈ 𝒟, μ * (∫ x, a x ^ 2) + ∑ i ∈ F, (ε i - μ) * (∫ x, a x * γ'.orbital i x) ^ 2 ≤ q a a

/-- The orbital equations of the density matrix `γ` in the potential `v`, with the energies `ε` and
the largest occupied energy `μ`, tested against bounded `H¹` functions of compact support. The
potential is `v = (¼ Δρ - τ + e) / ρ` with `τ = ½ ∑ nᵢ |∇φᵢ|²` and `e = ∑ nᵢ εᵢ φᵢ²`. -/
structure SolvesOrbitalEquations {N : ℕ} (ρ v : R3 → ℝ) (γ : DensityMatrix ℝ N)
    (g : ℕ → Fin 3 → R3 → ℝ) (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ) : Prop where
  density : γ.HasDensity ρ
  gradient : ∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i)
  kinetic : Summable fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, g i a x ^ 2)
  mem_iff : ∀ i, i ∈ F ↔ γ.occupation i = 2
  energy_le : ∀ i, γ.occupation i ≠ 0 → ε i ≤ μ ∧ (i ∉ F → ε i = μ)
  locallyIntegrable : LocallyIntegrable v volume
  bddAbove : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C
  formula : ∃ lap, IsWeakLaplacian ρ lap ∧ ∀ᵐ x, ∃ τ e : ℝ,
    HasSum (fun i => γ.occupation i * (1 / 2 * ∑ a, g i a x ^ 2)) τ ∧
    HasSum (fun i => γ.occupation i * (ε i * γ.orbital i x ^ 2)) e ∧
    v x * ρ x = lap x / 4 - τ + e
  equation : ∀ i, γ.occupation i ≠ 0 → ∀ a ga, MemLp a ∞ volume → HasCompactSupport a →
    HasH1Gradient a ga →
    1 / 2 * (∫ x, ∑ k, ga k x * g i k x) + ∫ x, v x * (a x * γ.orbital i x) =
      ε i * ∫ x, a x * γ.orbital i x
  lower_bound : ∀ a ga, MemLp a ∞ volume → HasCompactSupport a → HasH1Gradient a ga →
    μ * (∫ x, a x ^ 2) + ∑ i ∈ F, (ε i - μ) * (∫ x, a x * γ.orbital i x) ^ 2 ≤
      1 / 2 * (∫ x, ∑ k, ga k x ^ 2) + ∫ x, v x * a x ^ 2

/-- **The potential.** Every positive regular density has a potential with orbital equations. -/
def OrbitalEquationsExist : Prop :=
  ∀ (mol : Molecule) (N : ℕ) (ρ : R3 → ℝ), 1 ≤ N → IsRegularDensity mol N ρ → (∀ x, 0 < ρ x) →
    ∃ (v : R3 → ℝ) (γ : DensityMatrix ℝ N) (g : ℕ → Fin 3 → R3 → ℝ) (F : Finset ℕ) (ε : ℕ → ℝ)
      (μ : ℝ), SolvesOrbitalEquations ρ v γ g F ε μ

/-- The potential `v` is bounded relative to the nuclear attraction and smooth off the nuclei. -/
structure IsRegularPotential (mol : Molecule) (v : R3 → ℝ) : Prop where
  bounded : IsLocallyBounded fun x => v x + mol.potential x
  smooth : ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ

/-- **Regularity of the potential.** The potential of the orbital equations has a regular
representative, the occupied orbitals are continuous, and one of them has no zero. -/
def PotentialRegular : Prop :=
  ∀ (mol : Molecule) (N : ℕ) (ρ v : R3 → ℝ) (γ : DensityMatrix ℝ N) (g : ℕ → Fin 3 → R3 → ℝ)
    (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ),
    1 ≤ N → IsRegularDensity mol N ρ → (∀ x, 0 < ρ x) → SolvesOrbitalEquations ρ v γ g F ε μ →
    (∃ v', v' =ᵐ[volume] v ∧ IsRegularPotential mol v') ∧
    (∀ i, γ.occupation i ≠ 0 → ∃ φ, Continuous φ ∧ φ =ᵐ[volume] γ.orbital i) ∧
    ∃ i, γ.occupation i ≠ 0 ∧ ∃ φ, Continuous φ ∧ φ =ᵐ[volume] γ.orbital i ∧ ∀ x, φ x ≠ 0

/-- **Existence.** A regular potential with orbital equations for a continuous density is in `𝒞₂`,
and its density matrix is a ground state. -/
def OrbitalEquationsGiveGround : Prop :=
  ∀ (mol : Molecule) (N : ℕ) (ρ v : R3 → ℝ) (γ : DensityMatrix ℝ N) (g : ℕ → Fin 3 → R3 → ℝ)
    (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ),
    Continuous ρ → SolvesOrbitalEquations ρ v γ g F ε μ → IsRegularPotential mol v →
    InClosableClass ℝ v ∧ γ.IsGround v

/-- **Uniqueness.** Two potentials in `𝒞₂` that represent the same continuous density differ by a
constant, if one of them is regular and has a ground state with this density and with orbital
equations, whose orbitals are continuous, one of them without zeros. -/
def PotentialUnique : Prop :=
  ∀ (mol : Molecule) (N : ℕ) (ρ v v' : R3 → ℝ) (γ : DensityMatrix ℝ N) (g : ℕ → Fin 3 → R3 → ℝ)
    (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ),
    Continuous ρ → InClosableClass ℝ v → γ.IsGround v →
    SolvesOrbitalEquations ρ v γ g F ε μ → IsRegularPotential mol v →
    (∀ i, γ.occupation i ≠ 0 → ∃ φ, Continuous φ ∧ φ =ᵐ[volume] γ.orbital i) →
    (∃ i, γ.occupation i ≠ 0 ∧ ∃ φ, Continuous φ ∧ φ =ᵐ[volume] γ.orbital i ∧ ∀ x, φ x ≠ 0) →
    InClosableClass ℝ v' → Represents ℝ N v' ρ → ∃ c : ℝ, v' =ᵐ[volume] fun x => v x + c

/-- **Real matrices suffice.** For a real potential the class `𝒞₂` and the represented densities are
the same with real and with complex orbitals: a complex density matrix and its real part have the
same density and the same energies. -/
def RealMatricesSuffice : Prop :=
  ∀ v : R3 → ℝ, (InClosableClass ℂ v ↔ InClosableClass ℝ v) ∧
    (InClosableClass ℝ v → ∀ (N : ℕ) (ρ : R3 → ℝ), Represents ℂ N v ρ ↔ Represents ℝ N v ρ)

end MolecularGround
