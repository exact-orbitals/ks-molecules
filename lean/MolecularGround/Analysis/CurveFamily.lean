module

public import MolecularGround.Statements.Continuation

/-!
# Solutions on a curve in the complex plane

Every coordinate of every electron moves on the same curve `s ↦ s - i t σ(s)`. On the product of
these curves the equation of an eigenvector has a diagonal matrix (`IsCurveSolution`). A family of
such solutions, for all slopes `t` from `0` to `T`, starts with the eigenvector at `t = 0` and moves
along the curve without a change of its values as a function of complex positions (`IsCurveFamily`).
The weighted norm of the family grows only by a factor that does not depend on the size of `σ`
(`CurveEnergyBound`). The family exists, and it is the restriction of a family that is holomorphic in
the slope. For real parameters this family is `Ψ` in new coordinates (`CurveContinuation`).
-/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-! ## The curve -/

/-- `σ` is zero up to the distance `Y` from the origin, and it grows at most at the rate `C`. -/
structure IsSlope (C Y : ℝ) (σ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ σ
  zero : ∀ s, |s| ≤ Y → σ s = 0
  deriv_nonneg : ∀ s, 0 ≤ deriv σ s
  deriv_le : ∀ s, deriv σ s ≤ C
  second_le : ∀ s, |deriv (deriv σ) s| ≤ C / Y
  bounded : ∃ N, ∀ s, |σ s| ≤ N
  area_le : ∀ s, 2 * ∫ r in (0 : ℝ)..s, σ r ≤ s ^ 2

/-- The point `s - i t σ(s)` of the curve. -/
def curvePoint (σ : ℝ → ℝ) (t s : ℝ) : ℂ := s - t * σ s * Complex.I

/-- The derivative `1 - i t σ'(s)` of the curve. -/
def curveSpeed (σ : ℝ → ℝ) (t s : ℝ) : ℂ := 1 - t * deriv σ s * Complex.I

/-- The logarithmic derivative of the speed. -/
def curveDrift (σ : ℝ → ℝ) (t s : ℝ) : ℂ :=
  -(t * deriv (deriv σ) s * Complex.I) / curveSpeed σ t s

/-! ## The Coulomb energy at complex positions -/

/-- The inverse distance `1 / √∑ (aₖ - bₖ)²` of two complex positions. -/
def complexInverseDistance (a b : Fin 3 → ℂ) : ℂ := (∑ k, (a k - b k) ^ 2) ^ (-(1 / 2) : ℂ)

/-- The Coulomb energy of electrons at complex positions. -/
def Molecule.complexEnergy (mol : Molecule) {n : ℕ} (a : Fin n × Fin 3 → ℂ) : ℂ :=
  -(∑ j, ∑ b, mol.charge b *
      complexInverseDistance (fun k => a (j, k)) fun k => (mol.position b k : ℂ)) +
    ∑ j, ∑ k, if j < k then complexInverseDistance (fun i => a (j, i)) fun i => a (k, i) else 0

/-! ## Solutions on the curve -/

variable {n : ℕ}

/-- `u`, with the weak gradient `g`, solves the equation of an eigenvector with the energy `E` in
the coordinates `x` of the point `(x_p - i t σ(x_p))_p`. -/
structure IsCurveSolution (mol : Molecule) (E : ℝ) (σ : ℝ → ℝ) (t : ℝ) (u : Config n → ℂ)
    (g : Fin n × Fin 3 → Config n → ℂ) : Prop where
  hasH1Gradient : HasH1Gradient u g
  equation : ∀ η : Config n → ℝ, IsTest η →
    ∫ x, (∑ p, (2 * curveSpeed σ t (x p) ^ 2)⁻¹ *
        ((partialDeriv p η x - curveDrift σ t (x p) * η x) * g p x) +
      (mol.complexEnergy (fun p => curvePoint σ t (x p)) - E) * (η x * u x)) = 0

/-- `u t` is the function `Ψ` at the points `(x_p - i t σ(x_p))_p`, for `0 ≤ t ≤ T`, and `g t` is
its weak gradient in `x`. -/
structure IsCurveFamily (mol : Molecule) (E D T : ℝ) (σ : ℝ → ℝ) (Ψ : Config n → ℂ)
    (u : ℝ → Config n → ℂ) (g : ℝ → Fin n × Fin 3 → Config n → ℂ) : Prop where
  zero : u 0 =ᵐ[volume] Ψ
  solution : ∀ t ∈ Set.Icc 0 T, IsCurveSolution mol E σ t (u t) (g t)
  /-- Every exponential rate below `D` is kept. -/
  decay : ∀ r < D, ∀ t ∈ Set.Icc 0 T, MemLp (fun x => Real.exp (r * ‖x‖) • u t x) 2 volume ∧
    ∀ p, MemLp (fun x => Real.exp (r * ‖x‖) • g t p x) 2 volume
  /-- The family solves `∂_t u = ∑ V_p ∂_p u` with `V_p = -iσ(x_p) / (1 - i t σ'(x_p))`. This is
  said for the weighted norms. -/
  transport : ∀ m : Config n → ℝ, Continuous m → (∀ x, 0 ≤ m x ∧ m x ≤ 1 + ‖x‖) →
    ∀ c c' : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, 0 ≤ c t ∧ c t < D ∧
      HasDerivWithinAt c (c' t) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun s => ∫ x, Real.exp (2 * c s * m x) * ‖u s x‖ ^ 2)
      (2 * ∫ x, Real.exp (2 * c t * m x) * (c' t * m x * ‖u t x‖ ^ 2 +
        (star (u t x) * ∑ p, -(σ (x p) * Complex.I) / curveSpeed σ t (x p) * g t p x).re))
      (Set.Icc 0 T) t

/-- The points `z` with a distance less than `ρ` from the segment from `0` to `-iT`. -/
def slopeTube (ρ T : ℝ) : Set ℂ := Metric.thickening ρ (segment ℝ 0 (T • -Complex.I))

/-- `U z` is the function `Ψ` at the points `(x_p + z σ(x_p))_p`, for `z` near the segment from `0`
to `-iT`, and `G z` is its weak gradient. -/
structure IsCurveContinuation (mol : Molecule) (E D T ρ : ℝ) (σ : ℝ → ℝ) (Ψ : Config n → ℂ)
    (U : ℂ → Config n → ℂ) (G : ℂ → Fin n × Fin 3 → Config n → ℂ) : Prop where
  family : IsCurveFamily mol E D T σ Ψ (fun t => U (-(t * Complex.I)))
    fun t => G (-(t * Complex.I))
  memLp : ∀ z ∈ slopeTube ρ T, MemLp (U z) 2 volume
  holomorphic : ∀ b : Config n → ℂ, MemLp b 2 volume →
    DifferentiableOn ℂ (fun z => ∫ x, b x * U z x) (slopeTube ρ T)
  /-- For small real `s` the function is `Ψ` in the coordinates `x_p + s σ(x_p)`. -/
  real : ∀ᶠ s : ℝ in nhds 0, U s =ᵐ[volume] fun x => Ψ (WithLp.toLp 2 fun p => x p + s * σ (x p))

/-- **Continuation along the curve.** A localized solution that decays at every rate below `D` has a
continuation for every bounded slope that is zero at the coordinates of the nuclei, up to every
`T`. -/
def CurveContinuation : Prop :=
  ∀ (mol : Molecule) (n : ℕ) (E D : ℝ) (Ψ : Config n → ℂ), IsLocalizedSolution mol E Ψ → 0 < D →
    (∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • Ψ x) 2 volume) →
    ∀ (C Y : ℝ) (σ : ℝ → ℝ), IsSlope C Y σ → (∀ b k, |mol.position b k| ≤ Y) → ∀ T ≥ 0,
      ∃ U G, ∃ ρ > 0, IsCurveContinuation mol E D T ρ σ Ψ U G

/-- The function `√(1 + 2 ∑ ∫₀^{x_p} σ)`. It is at most `1 + |x|`, and it is `√(1 + |x|²)` where
the integrals are `x_p² / 2`. -/
def slopeRadius (σ : ℝ → ℝ) (x : Config n) : ℝ :=
  √(1 + 2 * ∑ p, ∫ r in (0 : ℝ)..x p, σ r)

/-- **The energy estimate on the curve.** With a weight whose rate decreases slowly in `t`, the norm
of a family grows at most by a factor that is explicit in `T`. The constants do not depend on the
bound of `σ`. -/
def CurveEnergyBound : Prop :=
  ∀ (mol : Molecule) (n : ℕ) (E D C : ℝ), 0 < D → 1 ≤ C → ∃ P ≥ 1,
    ∀ T ≥ 0, ∀ Y ≥ P * (1 + T) ^ P, ∀ σ, IsSlope C Y σ →
    ∀ (Ψ : Config n → ℂ) (u : ℝ → Config n → ℂ) (g : ℝ → Fin n × Fin 3 → Config n → ℂ),
      IsCurveFamily mol E D T σ Ψ u g → ∀ δ > 0, 8 * δ < D → ∀ t ∈ Set.Icc 0 T,
      ∫ x, Real.exp (2 * (D - δ - P * (1 + T) ^ P * t / Y) * slopeRadius σ x) * ‖u t x‖ ^ 2 ≤
        Real.exp (P * (1 + T) ^ P) *
          ∫ x, Real.exp (2 * (D - δ) * slopeRadius σ x) * ‖Ψ x‖ ^ 2

end MolecularGround
