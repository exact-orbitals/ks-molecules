module

public import Mathlib

/-! # Exterior contour phase coercivity

The admissible contour has angle `θ`, logarithmic slope `τ = ρ θ'`, and
`η = θ₁/4`. Write `α = arctan τ`; the fixed testing phase is
`β = -π/2 + 2η`. These are the four phase margins of the radial, angular,
attraction, and energy coefficients in the basic estimate.
-/

@[expose] public noncomputable section

namespace MolecularGround

private theorem continuum_cos_margin {η a : ℝ} (hη : 0 ≤ η)
    (ha : -Real.pi / 2 + η ≤ a) (ha' : a ≤ Real.pi / 2 - η) :
    Real.sin η ≤ Real.cos a := by
  have habs : |a| ≤ Real.pi / 2 - η := abs_le.2 ⟨by linarith, ha'⟩
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a)
    (show Real.pi / 2 - η ≤ Real.pi by linarith [Real.pi_pos]) habs
  rwa [Real.cos_pi_div_two_sub, Real.cos_abs] at h

/-- The margins of the phases on the exterior in the basic estimate. `phaseE` is the number
`2θ + arg E`, which is not reduced modulo `2π`. Where this phase is not in the range, `|E| ρ` is
small. -/
theorem continuum_exterior_phase_margins
    {δ η θ α phaseE : ℝ}
    (hη : 0 < η) (hδ : 12 * η < δ) (hδ' : δ < Real.pi / 16)
    (hθ : 4 * η ≤ θ) (hθ' : θ ≤ Real.pi / 2 + δ)
    (hα : 0 ≤ α) (hα' : α ≤ η)
    (hE : 4 * η ≤ phaseE) (hE' : phaseE ≤ Real.pi - 4 * η) :
    Real.sin η ≤ Real.cos (Real.pi / 2 - 2 * η - α) ∧
    Real.sin η ≤ Real.cos (Real.pi / 2 - 2 * η + α) ∧
    Real.sin η ≤ Real.cos (-Real.pi / 2 + θ - 2 * η + α) ∧
    Real.sin η ≤ Real.cos (-Real.pi / 2 + phaseE - 2 * η + α) := by
  refine ⟨continuum_cos_margin hη.le ?_ ?_, continuum_cos_margin hη.le ?_ ?_,
    continuum_cos_margin hη.le ?_ ?_, continuum_cos_margin hη.le ?_ ?_⟩ <;> linarith [Real.pi_pos]

/-- A real phase factor with one of the above margins is coercive after multiplication by
a nonnegative modulus. -/
theorem continuum_phase_coercive {η a m : ℝ} (hm : 0 ≤ m)
    (h : Real.sin η ≤ Real.cos a) :
    Real.sin η * m ≤ ((m : ℂ) * Complex.exp ((a : ℂ) * Complex.I)).re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero, one_mul,
    mul_one, add_zero]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right h hm

end MolecularGround
