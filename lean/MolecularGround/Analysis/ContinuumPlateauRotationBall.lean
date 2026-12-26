module

public import MolecularGround.Analysis.ContinuumPlateauAnalytic
public import MolecularGround.Analysis.ContinuumRadialCoulomb

open Metric Set

@[expose] public noncomputable section
namespace MolecularGround

/-- Rotation by a sufficiently small angle lies in the joint complex ball
from local analytic regularity. The estimate is uniform in the direction. -/
theorem continuumRotation_ball (x : R3) {δ : ℝ} (hδ : |δ|≤1) :
    dist (Complex.exp ((δ:ℂ)*Complex.I) • continuumRealEmbed x)
      (continuumRealEmbed x) ≤ 2 * |δ| *‖x‖ := by
  rw [dist_eq_norm,show Complex.exp ((δ:ℂ)*Complex.I) • continuumRealEmbed x-continuumRealEmbed x=(Complex.exp ((δ:ℂ)*Complex.I)-1) • continuumRealEmbed x by rw [sub_smul,one_smul],norm_smul]
  have hx : ‖continuumRealEmbed x‖=‖x‖ := realEmbed.norm_map x
  rw [hx]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  have hnorm : ‖(δ:ℂ)*Complex.I‖=|δ| := by simp [norm_mul]
  have h := Complex.norm_exp_sub_one_le (x:=(δ:ℂ)*Complex.I) (by rw [hnorm];exact hδ)
  rwa [hnorm] at h

theorem continuumRotation_mem_plateauBall (x : R3) {δ c s : ℝ}
    (hδ : |δ|≤1) (hstep : 2 * |δ| *‖x‖<c*s) :
    Complex.exp ((δ:ℂ)*Complex.I) • continuumRealEmbed x ∈
      ball (continuumRealEmbed x) (c*s) :=
  lt_of_le_of_lt (continuumRotation_ball x hδ) hstep

end MolecularGround
