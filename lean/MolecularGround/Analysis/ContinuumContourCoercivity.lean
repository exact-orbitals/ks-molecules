module

public import MolecularGround.Analysis.ContinuumContourGeometry

/-! # Pointwise principal coercivity on the exterior of the radial contour

This is the exterior main integrand in the basic estimate, after splitting
(U(qω)=-Z/q+U_{err}). The two derivatives are represented by their squared
norms and the state by its squared modulus. The resulting inequality retains
the exact Coulomb attraction and the recorded energy-phase coefficient.
The derivative-of-weight and cutoff errors are separate terms in the full estimate.
-/

open Complex

@[expose] public noncomputable section

namespace MolecularGround

/-- The four exterior terms and the Coulomb remainder, in the rotated form. -/
def continuumExteriorPrincipal (β θ τ phaseE r Eabs Z d₂ a₂ y₂ : ℝ) (err : ℂ) : ℂ :=
  let rot := Complex.exp ((↑(-β) : ℂ) * Complex.I)
  let slope := 1 + Complex.I * (τ : ℂ)
  (rot * slope⁻¹) * (↑(d₂/2 : ℝ) : ℂ) +
  (rot * slope) * (↑(a₂/(2*r^2) : ℝ) : ℂ) +
  (-(rot * slope * Complex.exp ((θ : ℂ)*Complex.I))) * (↑(Z/r*y₂ : ℝ) : ℂ) +
  (-(rot * slope * Complex.exp ((phaseE : ℂ)*Complex.I))) * (↑(Eabs*y₂ : ℝ) : ℂ) +
  (rot * slope * Complex.exp ((↑(2*θ) : ℂ)*Complex.I) * err) * (y₂ : ℂ)

private theorem continuum_real_mul_real (z : ℂ) (a : ℝ) :
    (z * (a : ℂ)).re = z.re * a := by
  simp [Complex.mul_re]

/-- The exterior principal coercivity in the valid energy-phase region, with the explicit
inverse-square Coulomb remainder. This inequality is pointwise, so it may subsequently
be integrated over the contour's radius and angular variables. -/
theorem continuumExteriorPrincipal_coercive
    {δ η θ τ phaseE r Eabs Z d₂ a₂ y₂ C : ℝ} (err : ℂ)
    (hη : 0 < η) (hδ : 12*η < δ) (hδ' : δ < Real.pi/16)
    (hθ : 4*η ≤ θ) (hθ' : θ ≤ Real.pi/2+δ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ η)
    (hE : 4*η ≤ phaseE) (hE' : phaseE ≤ Real.pi-4*η)
    (hr : 0 < r) (hEabs : 0 ≤ Eabs) (hZ : 0 ≤ Z)
    (hd₂ : 0 ≤ d₂) (ha₂ : 0 ≤ a₂) (hy₂ : 0 ≤ y₂) (hC : 0 ≤ C)
    (herr : ‖err‖ ≤ C/r^2) :
    let β := -Real.pi/2+2*η
    let m := Real.sqrt (1+τ^2)
    Real.sin η * m⁻¹ * (d₂/2) + Real.sin η * m * (a₂/(2*r^2)) +
      Real.sin η * m * (Z/r*y₂) + Real.sin η * m * (Eabs*y₂) -
      m * (C/r^2) * y₂ ≤ (continuumExteriorPrincipal β θ τ phaseE r Eabs Z d₂ a₂ y₂ err).re := by
  intro β m
  obtain ⟨h1,h2,h3,h4⟩ := continuumContour_four_coefficients hη hδ hδ' hθ hθ' hτ hτ' hE hE'
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hrot (a : ℝ) : ‖Complex.exp ((a : ℂ)*Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hsl : ‖1 + Complex.I * (τ : ℂ)‖ = m := by
    rw [continuumContour_slope_polar, continuumPhaseCoef, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hm, hrot, mul_one]
  have hn : ‖Complex.exp ((↑(-β) : ℂ)*Complex.I) * (1+Complex.I*(τ : ℂ)) *
      Complex.exp ((↑(2*θ) : ℂ)*Complex.I) * err‖ = m * ‖err‖ := by
    simp only [norm_mul, hrot, hsl, one_mul, mul_one]
  have hre : -(m * (C/r^2)) ≤ (Complex.exp ((↑(-β) : ℂ)*Complex.I) *
      (1+Complex.I*(τ : ℂ)) * Complex.exp ((↑(2*θ) : ℂ)*Complex.I) * err).re := by
    have hh := Complex.abs_re_le_norm (Complex.exp ((↑(-β) : ℂ)*Complex.I) *
      (1+Complex.I*(τ : ℂ)) * Complex.exp ((↑(2*θ) : ℂ)*Complex.I) * err)
    rw [hn] at hh
    have hh' := (abs_le.1 hh).1
    linarith [mul_le_mul_of_nonneg_left herr hm]
  unfold continuumExteriorPrincipal
  simp only [Complex.add_re, continuum_real_mul_real]
  have h1' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ d₂/2 by positivity)
  have h2' := mul_le_mul_of_nonneg_right h2 (show 0 ≤ a₂/(2*r^2) by positivity)
  have h3' := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Z/r*y₂ by positivity)
  have h4' := mul_le_mul_of_nonneg_right h4 (show 0 ≤ Eabs*y₂ by positivity)
  have he' := mul_le_mul_of_nonneg_right hre hy₂
  linarith

end MolecularGround
