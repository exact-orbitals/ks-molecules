module

public import MolecularGround.Analysis.ContinuumContourPointwise

/-! Positive inner kinetic coefficients for the contour of the basic estimate, before
the compact local potential/weight losses. -/

open Complex

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumInteriorKinetic_phase {η β : ℝ} (hη : 0≤η)
    (hβ : -Real.pi/2+2*η≤β) (hβ' : β≤0) :
    Real.sin (2*η)≤(Complex.exp ((-β:ℝ)*Complex.I)).re := by
  rw [Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]
  rw [← Real.cos_pi_div_two_sub,← Real.cos_neg β]
  apply Real.strictAntiOn_cos.antitoneOn
  · constructor <;> linarith [Real.pi_pos]
  · constructor <;> linarith [Real.pi_pos]
  · linarith

end MolecularGround
