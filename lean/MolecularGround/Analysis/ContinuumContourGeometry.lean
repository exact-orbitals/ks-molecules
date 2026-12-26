module

public import MolecularGround.Analysis.ContinuumContourPhases

/-! # Radial contour geometry and coercive factors

The contour is `q(ρ)=ρ exp(iθ(ρ))`. Its derivative is
`exp(iθ)(1+iρ θ')`. We verify these identities without imposing monotonicity
of θ (the contour-changing lemma does not need it). The exterior coercivity
lemma uses `τ=ρ θ'∈[0,η]` and `α=arctan τ`.
-/

open Complex

@[expose] public noncomputable section

namespace MolecularGround

/-- A polar-form coefficient with positive real modulus and an unrestricted recorded phase. -/
def continuumPhaseCoef (m a : ℝ) : ℂ := (m : ℂ) * Complex.exp ((a : ℂ) * Complex.I)

private theorem continuumPhaseCoef_mul (m n a b : ℝ) :
    continuumPhaseCoef m a * continuumPhaseCoef n b =
      continuumPhaseCoef (m*n) (a+b) := by
  unfold continuumPhaseCoef
  push_cast
  rw [show ((a : ℂ) + (b : ℂ)) * Complex.I = (a : ℂ)*Complex.I + (b : ℂ)*Complex.I by ring,
    Complex.exp_add]
  ring

private theorem continuumPhaseCoef_inv (m a : ℝ) :
    (continuumPhaseCoef m a)⁻¹ = continuumPhaseCoef m⁻¹ (-a) := by
  unfold continuumPhaseCoef
  push_cast
  rw [mul_inv_rev, neg_mul, Complex.exp_neg]
  ring

private theorem continuumPhaseCoef_neg (m a : ℝ) :
    -continuumPhaseCoef m a = continuumPhaseCoef m (a-Real.pi) := by
  unfold continuumPhaseCoef
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- The complex contour slope has its ordinary polar representation. -/
theorem continuumContour_slope_polar (τ : ℝ) :
    1 + Complex.I * (τ : ℂ) =
      continuumPhaseCoef (Real.sqrt (1+τ^2)) (Real.arctan τ) := by
  have hs : 0 < Real.sqrt (1+τ^2) := by positivity
  apply Complex.ext
  · simp only [continuumPhaseCoef, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_re, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one,
      Real.exp_zero, one_mul, Real.cos_arctan]
    field_simp
  · simp only [continuumPhaseCoef, Complex.add_im, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one,
      Real.exp_zero, one_mul, Real.sin_arctan]
    field_simp

/-- Real parts of the four physical exterior coefficients in the basic estimate.
The phase condition for the energy is the recorded one; if it fails the alternate
small-energy condition must be used instead. -/
theorem continuumContour_four_coefficients {δ η θ τ phaseE : ℝ}
    (hη : 0 < η) (hδ : 12*η < δ) (hδ' : δ < Real.pi/16)
    (hθ : 4*η ≤ θ) (hθ' : θ ≤ Real.pi/2+δ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ η)
    (hE : 4*η ≤ phaseE) (hE' : phaseE ≤ Real.pi-4*η) :
    let β := -Real.pi/2 + 2*η
    let m := Real.sqrt (1+τ^2)
    Real.sin η * m⁻¹ ≤ (Complex.exp ((↑(-β) : ℂ) * Complex.I) *
      (1 + Complex.I * (τ : ℂ))⁻¹).re ∧
    Real.sin η * m ≤ (Complex.exp ((↑(-β) : ℂ) * Complex.I) *
      (1 + Complex.I * (τ : ℂ))).re ∧
    Real.sin η * m ≤ (-(Complex.exp ((↑(-β) : ℂ) * Complex.I) *
      (1 + Complex.I * (τ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))).re ∧
    Real.sin η * m ≤ (-(Complex.exp ((↑(-β) : ℂ) * Complex.I) *
      (1 + Complex.I * (τ : ℂ)) * Complex.exp ((phaseE : ℂ) * Complex.I))).re := by
  intro β m
  let α := Real.arctan τ
  have ha : 0 ≤ α := Real.arctan_nonneg.2 hτ
  have ha' : α ≤ η := (Real.arctan_le_self hτ).trans hτ'
  obtain ⟨h1,h2,h3,h4⟩ := continuum_exterior_phase_margins hη hδ hδ' hθ hθ' ha ha' hE hE'
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hpol : 1 + Complex.I * (τ : ℂ) = continuumPhaseCoef m α :=
    continuumContour_slope_polar τ
  have hexp (a : ℝ) : Complex.exp ((a : ℂ)*Complex.I) = continuumPhaseCoef 1 a := by
    simp [continuumPhaseCoef]
  rw [hpol, hexp (-β), hexp θ, hexp phaseE, continuumPhaseCoef_inv]
  simp only [continuumPhaseCoef_mul, one_mul, mul_one, continuumPhaseCoef_neg]
  have e1 : -β + -α = Real.pi/2-2*η-α := by dsimp [β]; ring
  have e2 : -β + α = Real.pi/2-2*η+α := by dsimp [β]; ring
  have e3 : -β + α + θ - Real.pi = -Real.pi/2+θ-2*η+α := by dsimp [β]; ring
  have e4 : -β + α + phaseE - Real.pi = -Real.pi/2+phaseE-2*η+α := by dsimp [β]; ring
  rw [e3,e4,e1,e2]
  exact ⟨continuum_phase_coercive (inv_nonneg.2 hm) h1,
    continuum_phase_coercive hm h2, continuum_phase_coercive hm h3,
    continuum_phase_coercive hm h4⟩

end MolecularGround
