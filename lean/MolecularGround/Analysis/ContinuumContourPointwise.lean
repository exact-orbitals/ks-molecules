module

public import MolecularGround.Analysis.ContinuumContourWeight

/-! Fully absorbed exterior pointwise form: the contour principal terms
and the exact radial testing derivative errors are treated together, for
both alternatives of (P). This is the integrand estimate of the basic estimate,
before inserting the polar weak form and handling the interior region. -/

open Complex

@[expose] public noncomputable section

namespace MolecularGround

/-- The exterior weighted form integrand. D is the weighted radial derivative,
a₂ the squared angular-gradient norm, V the weighted value. -/
def continuumExteriorWeightedForm (η θ τ phaseE r Eabs Z a₂ μp θp : ℝ) (err V D : ℂ) : ℂ :=
  let β := -Real.pi/2+2*η
  continuumExteriorPrincipal β θ τ phaseE r Eabs Z (‖D‖^2) a₂ (‖V‖^2) err +
    (Complex.exp ((↑(-β):ℂ)*Complex.I) / (2*(1+Complex.I*(τ:ℂ)))) *
      (continuumWeightedRadialProduct μp θp 0 V D - star D*D)

theorem continuumExteriorWeightedForm_coercive
    {δ η θ τ phaseE r Eabs Z a₂ C μp θp ε σ : ℝ} (err V D : ℂ)
    (hη : 0 < η) (hδ : 12*η < δ) (hδ' : δ < Real.pi/16)
    (hθ : 4*η ≤ θ) (hθ' : θ ≤ Real.pi/2+δ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ η)
    (hr : 0 < r) (hEabs : 0 ≤ Eabs) (hZ : 0 ≤ Z) (ha₂ : 0 ≤ a₂) (hC : 0 ≤ C)
    (herr : ‖err‖ ≤ C/r^2) (hR : C/r ≤ Real.sin η * Z/4)
    (hP : (4*η ≤ phaseE ∧ phaseE ≤ Real.pi-4*η) ∨ Eabs*r ≤ Real.sin η * Z/8)
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hμ : |μp| * Real.sqrt r ≤ ε) (hθp : |θp| * Real.sqrt r ≤ σ)
    (hsmallD : (2*ε+σ)/4+(ε^2+σ*ε)/2 ≤ Real.sin η/8)
    (hsmallV : (2*ε+σ)/4+(ε^2+σ*ε)/2 ≤ Real.sin η*Z/4) :
    (Real.sin η/8)*‖D‖^2 + (Real.sin η/2)*(a₂/(2*r^2)) +
      (Real.sin η*Z/4)*(‖V‖^2/r) + (Real.sin η/2)*(Eabs*‖V‖^2) ≤
      (continuumExteriorWeightedForm η θ τ phaseE r Eabs Z a₂ μp θp err V D).re := by
  let β := -Real.pi/2+2*η
  let m := Real.sqrt (1+τ^2)
  have hm₁ : 1 ≤ m := by
    change _ ≤ Real.sqrt _
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hm₂ : m ≤ 2 := by
    change Real.sqrt _ ≤ _
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_four, sq_nonneg (1-τ), mul_nonneg hτ (show 0 ≤ 1-τ by linarith [Real.pi_lt_four])]
  have hsin : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi hη.le (by linarith [Real.pi_pos])
  have hm_inv : (1:ℝ)/2 ≤ m⁻¹ := by
    rw [one_div]
    exact (inv_le_inv₀ (by norm_num) (lt_of_lt_of_le zero_lt_one hm₁)).2 hm₂
  have hp := continuumExteriorPrincipal_conditionP err hη hδ hδ' hθ hθ' hτ hτ'
    hr hEabs hZ (sq_nonneg ‖D‖) ha₂ (sq_nonneg ‖V‖) hC herr hR hP
  change Real.sin η*m⁻¹*(‖D‖^2/2)+Real.sin η*m*(a₂/(2*r^2))+
      (Real.sin η/2)*m*(Z/r*‖V‖^2)+(Real.sin η/2)*m*(Eabs*‖V‖^2) ≤
    (continuumExteriorPrincipal β θ τ phaseE r Eabs Z (‖D‖^2) a₂ (‖V‖^2) err).re at hp
  have he := continuumWeightedRadialExterior_error (τ:=τ) (β:=β) V D hr hε hσ hμ hθp
  let E := (Complex.exp ((↑(-β):ℂ)*Complex.I) / (2*(1+Complex.I*(τ:ℂ)))) *
    (continuumWeightedRadialProduct μp θp 0 V D - star D*D)
  have he' := (abs_le.mp (Complex.abs_re_le_norm E)).1
  change ‖E‖ ≤ _ at he
  have hD := mul_le_mul_of_nonneg_right hsmallD (sq_nonneg ‖D‖)
  have hV := mul_le_mul_of_nonneg_right hsmallV (div_nonneg (sq_nonneg ‖V‖) hr.le)
  have hrad := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_inv hsin)
    (show 0 ≤ ‖D‖^2/2 by positivity)
  have hang := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm₁ hsin)
    (show 0 ≤ a₂/(2*r^2) by positivity)
  have hatt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ Real.sin η/2 by positivity))
    (show 0 ≤ Z/r*‖V‖^2 by positivity)
  have hEn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ Real.sin η/2 by positivity))
    (show 0 ≤ Eabs*‖V‖^2 by positivity)
  change _ ≤ (continuumExteriorPrincipal β θ τ phaseE r Eabs Z (‖D‖^2) a₂ (‖V‖^2) err + E).re
  rw [Complex.add_re]
  have hAttEq : Z/r*‖V‖^2 = Z*(‖V‖^2/r) := by ring
  rw [hAttEq] at hp hatt
  have hAngPos : 0 ≤ Real.sin η*(a₂/(2*r^2)) := by positivity
  rw [mul_add] at he
  nlinarith only [hp,he,he',hD,hV,hrad,hang,hatt,hEn,hAngPos]

end MolecularGround
