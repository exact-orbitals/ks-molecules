module

public import MolecularGround.Analysis.ContinuumContourCoercivity

/-! The other branch of condition (P): the energy term can have any angle
where its magnitude times radius is sufficiently small. The exact Coulomb
attraction absorbs it as well as the inverse-square remainder. -/

open Complex

@[expose] public noncomputable section

namespace MolecularGround

theorem continuumExteriorPrincipal_invalid_phase
    {δ η θ τ phaseE r Eabs Z d₂ a₂ y₂ C : ℝ} (err : ℂ)
    (hη : 0 < η) (hδ : 12*η < δ) (hδ' : δ < Real.pi/16)
    (hθ : 4*η ≤ θ) (hθ' : θ ≤ Real.pi/2+δ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ η)
    (hr : 0 < r) (hEabs : 0 ≤ Eabs) (hZ : 0 ≤ Z)
    (hd₂ : 0 ≤ d₂) (ha₂ : 0 ≤ a₂) (hy₂ : 0 ≤ y₂) (hC : 0 ≤ C)
    (herr : ‖err‖ ≤ C/r^2) :
    let β := -Real.pi/2+2*η
    let m := Real.sqrt (1+τ^2)
    Real.sin η * m⁻¹ * (d₂/2) + Real.sin η * m * (a₂/(2*r^2)) +
      Real.sin η * m * (Z/r*y₂) - m * (Eabs*y₂) - m * (C/r^2) * y₂ ≤
      (continuumExteriorPrincipal β θ τ phaseE r Eabs Z d₂ a₂ y₂ err).re := by
  intro β m
  have hbase := continuumExteriorPrincipal_coercive (phaseE := Real.pi/2) (Eabs := 0)
    err hη hδ hδ' hθ hθ' hτ hτ' (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    hr le_rfl hZ hd₂ ha₂ hy₂ hC herr
  change _ ≤ (continuumExteriorPrincipal β θ τ _ r 0 Z d₂ a₂ y₂ err).re at hbase
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hrot (a : ℝ) : ‖Complex.exp ((a : ℂ)*Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hsl : ‖1+Complex.I*(τ:ℂ)‖ = m := by
    rw [continuumContour_slope_polar, continuumPhaseCoef, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hm, hrot, mul_one]
  let energy : ℂ := -(Complex.exp ((↑(-β):ℂ)*Complex.I) * (1+Complex.I*(τ:ℂ)) *
    Complex.exp ((phaseE:ℂ)*Complex.I)) * (↑(Eabs*y₂):ℂ)
  have hnorm : ‖energy‖ = m*(Eabs*y₂) := by
    dsimp [energy]
    rw [norm_mul,norm_neg,norm_mul,norm_mul,hrot,hsl,hrot,one_mul,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hEabs hy₂)]
  have henergy := (abs_le.mp (Complex.abs_re_le_norm energy)).1
  rw [hnorm] at henergy
  have he : continuumExteriorPrincipal β θ τ phaseE r Eabs Z d₂ a₂ y₂ err =
      continuumExteriorPrincipal β θ τ (Real.pi/2) r 0 Z d₂ a₂ y₂ err + energy := by
    unfold continuumExteriorPrincipal energy
    simp
    ring
  rw [he,Complex.add_re]
  simp only [zero_mul,mul_zero,add_zero] at hbase
  linarith

/-- Both branches of (P) give positive exterior energy, after choosing
the large-radius and small-energy constants in the stated order. -/
theorem continuumExteriorPrincipal_conditionP
    {δ η θ τ phaseE r Eabs Z d₂ a₂ y₂ C : ℝ} (err : ℂ)
    (hη : 0 < η) (hδ : 12*η < δ) (hδ' : δ < Real.pi/16)
    (hθ : 4*η ≤ θ) (hθ' : θ ≤ Real.pi/2+δ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ η)
    (hr : 0 < r) (hEabs : 0 ≤ Eabs) (hZ : 0 ≤ Z)
    (hd₂ : 0 ≤ d₂) (ha₂ : 0 ≤ a₂) (hy₂ : 0 ≤ y₂) (hC : 0 ≤ C)
    (herr : ‖err‖ ≤ C/r^2)
    (hR : C/r ≤ Real.sin η * Z/4)
    (hP : (4*η ≤ phaseE ∧ phaseE ≤ Real.pi-4*η) ∨ Eabs*r ≤ Real.sin η * Z/8) :
    let β := -Real.pi/2+2*η
    let m := Real.sqrt (1+τ^2)
    Real.sin η * m⁻¹ * (d₂/2) + Real.sin η * m * (a₂/(2*r^2)) +
      (Real.sin η/2) * m * (Z/r*y₂) + (Real.sin η/2) * m * (Eabs*y₂) ≤
      (continuumExteriorPrincipal β θ τ phaseE r Eabs Z d₂ a₂ y₂ err).re := by
  intro β m
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hsin : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi hη.le (by linarith [Real.pi_pos])
  have hsin' : Real.sin η ≤ 1 := Real.sin_le_one _
  have hR' : C/r^2 ≤ Real.sin η * (Z/r)/4 := by
    have h := div_le_div_of_nonneg_right hR hr.le
    convert h using 1 <;> ring
  have hR'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR' hm) hy₂
  rcases hP with ⟨hphase,hphase'⟩ | hsmall
  · have h := continuumExteriorPrincipal_coercive err hη hδ hδ' hθ hθ' hτ hτ'
      hphase hphase' hr hEabs hZ hd₂ ha₂ hy₂ hC herr
    have hpos : 0 ≤ Real.sin η * m * (Z/r*y₂) := by positivity
    have hpos' : 0 ≤ Real.sin η * m * (Eabs*y₂) := by positivity
    change _ ≤ (continuumExteriorPrincipal β θ τ phaseE r Eabs Z d₂ a₂ y₂ err).re at h
    nlinarith
  · have h := continuumExteriorPrincipal_invalid_phase (phaseE := phaseE) err hη hδ hδ' hθ hθ' hτ hτ'
      hr hEabs hZ hd₂ ha₂ hy₂ hC herr
    have hs : Eabs ≤ Real.sin η * (Z/r)/8 := by
      have hh := (le_div_iff₀ hr).2 hsmall
      convert hh using 1 <;> ring
    have hs' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hm) hy₂
    have hpos : 0 ≤ Real.sin η * m * (Z/r*y₂) := by positivity
    have hpos' : 0 ≤ m * (Eabs*y₂) := by positivity
    have hsinE := mul_le_mul_of_nonneg_right hsin' hpos'
    change _ ≤ (continuumExteriorPrincipal β θ τ phaseE r Eabs Z d₂ a₂ y₂ err).re at h
    nlinarith

end MolecularGround
