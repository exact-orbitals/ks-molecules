module

public import MolecularGround.Eigenvectors

/-!
# One removal of electrons

Five statements remove electrons from a localized eigenvector until one or two are left. A weighted
identity (`WeightedIdentity`) gives the directions in which electrons leave (`EscapeExists`) and two
estimates for a weight close to the exponential rate: the other electrons stay near the nuclei
(`StayingEstimate`), and the wave function varies slowly with the positions of the electrons that
leave (`SlowVariation`). So the electrons that stay are left in a localized eigenvector of their own
(`IonAtInfinity`). At least one electron stays (`NoCompleteEscape`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian Gradient

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Functions in `H²` -/

/-- The function `(H_n - E) v` for `v` in `H²` with the weak Laplacian `lv`. -/
def Molecule.shifted (mol : Molecule) {n : ℕ} (E : ℝ) (v lv : Config n → ℂ) (x : Config n) : ℂ :=
  -(1 / 2 : ℝ) • lv x + (mol.coulombEnergy x - E) • v x

/-- The second derivative `∂²F/∂xᵢ∂xⱼ`. -/
def hessian {ι : Type*} [Fintype ι] [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ) (i j : ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  partialDeriv i (partialDeriv j F) x

/-- The gradient of `e^F v`, where `dv` is the gradient of `v`. -/
def weightedGradient {ι : Type*} [Fintype ι] [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → ℂ) (dv : ι → EuclideanSpace ℝ ι → ℂ) (i : ι)
    (x : EuclideanSpace ℝ ι) : ℂ :=
  Real.exp (F x) • (dv i x + partialDeriv i F x • v x)

/-- The function `∇F · ∇u + ½ ΔF u` for `u = e^F v`. The map `u ↦ ∇F · ∇u + ½ ΔF u` is the
antisymmetric part of `e^F (H_n - E) e^{-F}`. -/
def weightedDrift {ι : Type*} [Fintype ι] [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → ℂ) (dv : ι → EuclideanSpace ℝ ι → ℂ) (x : EuclideanSpace ℝ ι) : ℂ :=
  ∑ i, partialDeriv i F x • weightedGradient F v dv i x +
    (1 / 2 * Δ F x * Real.exp (F x)) • v x

/-- **Weighted identity.** For a smooth weight `F`, a function `v` in `H²` with compact support and
`u = e^F v`,
`2 ‖𝒜u‖² + ∫ F''[∇u, ∇ū] + ∫ (F''[∇F, ∇F] - ¼ Δ²F - ∇F · ∇W) |u|² = 2 Re ⟨e^F (H_n - E) v, 𝒜u⟩`.
Here `W` is the Coulomb energy and `𝒜u = ∇F · ∇u + ½ ΔF u`. -/
def WeightedIdentity : Prop :=
  ∀ (mol : Molecule) (n : ℕ) (E : ℝ) (F : Config n → ℝ) (v lv : Config n → ℂ)
    (dv : Fin n × Fin 3 → Config n → ℂ),
    ContDiff ℝ ∞ F → HasH2Laplacian v dv lv → HasCompactSupport v →
    Integrable (fun x => fderiv ℝ mol.coulombEnergy x (∇ F x) * ‖Real.exp (F x) • v x‖ ^ 2) ∧
    2 * (∫ x, ‖weightedDrift F v dv x‖ ^ 2) +
      (∫ x, ∑ i, ∑ j, hessian F i j x *
        (inner ℂ (weightedGradient F v dv i x) (weightedGradient F v dv j x)).re) +
      (∫ x, (∑ i, ∑ j, hessian F i j x * partialDeriv i F x * partialDeriv j F x -
        1 / 4 * Δ (Δ F) x) * ‖Real.exp (F x) • v x‖ ^ 2) -
      (∫ x, fderiv ℝ mol.coulombEnergy x (∇ F x) * ‖Real.exp (F x) • v x‖ ^ 2) =
    2 * ∫ x, (inner ℂ (Real.exp (F x) • mol.shifted E v lv x) (weightedDrift F v dv x)).re

/-! ## Directions of escape -/

/-- **Escape data exist.** From every localized eigenvector some electrons leave at its full
exponential rate, in an open cone of directions, while the others stay. -/
def EscapeExists : Prop :=
  ∀ (mol : Molecule) (n : ℕ) (E : ℝ) (Ψ : Spins n → Config n → ℂ), 1 ≤ n →
    IsLocalizedEigenvector mol E Ψ →
    ∃ (m q : ℕ) (e : Division n m q) (D : ℝ) (𝒞 : Set (Config m)), IsEscape Ψ e D 𝒞

/-! ## Two estimates with weights -/

/-- The setting of the two estimates. The weight is `exp(D|X| + f(X))` in the positions `X` of the
electrons that leave, where `f` is small compared to `|X|`. The function `v` in `H²` lives over the
compact set `K` of directions, at distances `|X| ≥ R` and where the other electrons are nearer than
`a|X|`. -/
structure IsWeightedPatch {n m q : ℕ} (e : Division n m q) (K : Set (Config m)) (a δ R : ℝ)
    (f : Config m → ℝ) (v lv : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ f {0}ᶜ
  deriv_le : ∀ j ∈ Finset.Icc 1 4, ∀ X ∈ coneOver K, R ≤ ‖X‖ →
    ‖iteratedFDeriv ℝ j f X‖ ≤ δ * ‖X‖ ^ (1 - j : ℤ)
  memH2 : HasH2Laplacian v dv lv
  support : ∀ x, v x ≠ 0 → e.leaving x ∈ coneOver K ∧ R ≤ ‖e.leaving x‖ ∧
    ‖e.staying x‖ ≤ a * ‖e.leaving x‖

/-- The exponent `D|X| + f(X)` of the weight, as a function of all positions. -/
def Division.exponent {n m q : ℕ} (e : Division n m q) (D : ℝ) (f : Config m → ℝ)
    (x : Config n) : ℝ :=
  D * ‖e.leaving x‖ + f (e.leaving x)

/-- **The electrons that stay.** Let `U = e^F v` and `S = e^F (H_n - L + ½D²) v`. An exponential
weight in the electrons that stay is bounded by `U` without a weight and by `S` with a weight. The
constants do not depend on `f`, `R` and `v`. -/
def StayingEstimate : Prop :=
  ∀ (mol : Molecule) (n m q : ℕ) (e : Division n m q) (D L : ℝ) (𝒞 K : Set (Config m)),
    1 ≤ m → 0 < D → IsDirectionCone 𝒞 → IsCompact K → K ⊆ 𝒞 → ∀ lam > 0,
    ∃ β > 0, ∃ a > 0, ∃ δ > 0, ∃ R₀ > 0, ∃ C : NNReal, ∀ R ≥ R₀, ∀ f v lv dv,
      IsWeightedPatch e K a δ R f v lv dv →
      MemLp (fun x => Real.exp (e.exponent D f x + lam * ‖e.staying x‖) • v x) 2 volume →
      eLpNorm (fun x => Real.exp (e.exponent D f x + β * ‖e.staying x‖) • v x) 2 volume ≤
        C * (eLpNorm (fun x => Real.exp (e.exponent D f x) • v x) 2 volume +
          eLpNorm (fun x => Real.exp (e.exponent D f x + lam * ‖e.staying x‖) •
            mol.shifted (L - 1 / 2 * D ^ 2) v lv x) 2 volume)

/-- **Slow variation.** The gradient of `U = e^F v` in the positions of the electrons that leave is
small compared to `U`, up to the source `S = e^F (H_n - L + ½D²) v`. -/
def SlowVariation : Prop :=
  ∀ (mol : Molecule) (n m q : ℕ) (e : Division n m q) (D L : ℝ) (𝒞 K : Set (Config m)),
    1 ≤ m → 0 < D → IsDirectionCone 𝒞 → IsCompact K → K ⊆ 𝒞 →
    ∃ a > 0, ∃ δ₀ > 0, ∃ R₀ > 0, ∃ C : ℝ, ∀ δ ∈ Set.Ioc 0 δ₀, ∀ R ≥ R₀, ∀ f v lv dv,
      IsWeightedPatch e K a δ R f v lv dv →
      MemLp (fun x => (√‖e.leaving x‖ * Real.exp (e.exponent D f x)) • v x) 2 volume →
      ∑ p : Fin m × Fin 3, eLpNorm (weightedGradient (e.exponent D f) v dv (e (.inl p.1), p.2))
          2 volume ^ 2 ≤
        ENNReal.ofReal (C * (δ + 1 / R)) *
          eLpNorm (fun x => Real.exp (e.exponent D f x) • v x) 2 volume ^ 2 +
        ENNReal.ofReal C * eLpNorm (fun x => (√‖e.leaving x‖ * Real.exp (e.exponent D f x)) •
          mol.shifted (L - 1 / 2 * D ^ 2) v lv x) 2 volume ^ 2

/-! ## The electrons that are left -/

/-- **The ion at infinity.** When electrons leave at the rate `D`, the others are left in a
localized eigenvector with the energy `E + ½D²`, and every zero stays. If no electron is left, this
says that `E + ½D² = 0`. -/
def IonAtInfinity : Prop :=
  ∀ (mol : Molecule) (n m q : ℕ) (E D : ℝ) (Ψ : Spins n → Config n → ℂ) (e : Division n m q)
    (𝒞 : Set (Config m)),
    IsLocalizedEigenvector mol E Ψ → IsEscape Ψ e D 𝒞 →
    ∃ w : Spins q → Config q → ℂ, IsLocalizedEigenvector mol (E + 1 / 2 * D ^ 2) w ∧
      ∀ p, VanishesAt p Ψ → VanishesAt p w

/-- **No complete escape.** From a localized eigenvector of at least two electrons never all
electrons leave together. -/
def NoCompleteEscape : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n m : ℕ) (E D : ℝ) (Ψ : Spins n → Config n → ℂ)
    (e : Division n m 0) (𝒞 : Set (Config m)),
    2 ≤ n → IsLocalizedEigenvector mol E Ψ → ¬ IsEscape Ψ e D 𝒞

end MolecularGround
