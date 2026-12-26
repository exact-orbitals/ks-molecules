module

public import MolecularGround.Analysis.ContinuumSobolevPhase

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround
/-- Radial smoothness at the origin uses only the exact flat interior of the
contour, while away from it the norm is smooth. -/
theorem continuumRadialProfile_contDiff (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (R : ℝ) (hR : 0<R) (hflat : ∀ t<R, φ t=φ 0) :
    ContDiff ℝ ∞ (fun x : R3 => φ ‖x‖) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x=0
  · subst x
    apply (contDiffAt_const (c:=φ 0)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:R3) hR] with y hy
    exact hflat ‖y‖ (by simpa [mem_ball,dist_zero_right] using hy)
  · exact hφ.contDiffAt.comp x (contDiff_id.contDiffAt.norm ℝ hx)

theorem continuumNorm_fderiv_bound (x : R3) : ‖fderiv ℝ (norm : R3 → ℝ) x‖ ≤ 1 := by
  have hL : LipschitzWith 1 (norm : R3 → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hL

/-- Uniform derivative bound for a flat-at-zero radial profile. -/
theorem continuumRadialProfile_partialDeriv_bound (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (R C : ℝ) (hR : 0<R) (hC : 0≤C) (hflat : ∀ t<R, φ t=φ 0)
    (hd : ∀ t, |deriv φ t|≤C) (i : Fin 3) (x : R3) :
    |partialDeriv i (fun y : R3 => φ ‖y‖) x|≤C := by
  by_cases hx : x=0
  · subst x
    have he : (fun y : R3 => φ ‖y‖) =ᶠ[𝓝 0] (fun _ => φ 0) := by
      filter_upwards [Metric.ball_mem_nhds (0:R3) hR] with y hy
      exact hflat ‖y‖ (by simpa [mem_ball,dist_zero_right] using hy)
    unfold partialDeriv
    rw [he.fderiv_eq]
    simp [hC]
  · have hn := (contDiff_id.contDiffAt.norm ℝ hx : ContDiffAt ℝ ∞ (norm : R3→ℝ) x).differentiableAt (by simp)
    have hp := ((hφ.differentiable (by simp) ‖x‖).hasDerivAt).comp_hasFDerivAt x hn.hasFDerivAt
    change HasFDerivAt (fun y : R3 => φ ‖y‖) _ x at hp
    unfold partialDeriv
    rw [hp.fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul]
    have hn' := (fderiv ℝ (norm : R3→ℝ) x).le_opNorm (EuclideanSpace.single i (1:ℝ))
    have hunit : ‖EuclideanSpace.single i (1:ℝ)‖=1 := by simp [EuclideanSpace.single,PiLp.norm_single]
    rw [hunit,mul_one,Real.norm_eq_abs] at hn'
    exact (mul_le_mul (hd ‖x‖) (hn'.trans (continuumNorm_fderiv_bound x))
      (abs_nonneg _) hC).trans (by ring_nf; exact le_rfl)

/-- The radial profile is a bounded smooth multiplier if its value and
first derivative are bounded. This applies to phase and bounded weights. -/
theorem continuumRadialProfile_boundedSmooth (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (R C D : ℝ) (hR : 0<R) (hC : 0≤C) (hflat : ∀ t<R, φ t=φ 0)
    (hd : ∀ t, |deriv φ t|≤C) (hb : ∀ t, |φ t|≤D) :
    IsBoundedSmooth (fun x : R3 => φ ‖x‖) :=
  ⟨continuumRadialProfile_contDiff φ hφ R hR hflat,⟨D,fun x => hb ‖x‖⟩,
    ⟨C,continuumRadialProfile_partialDeriv_bound φ hφ R C hR hC hflat hd⟩⟩

/-- Exact derivative of the radial profile away from the flat origin. -/
theorem continuumRadialProfile_partialDeriv (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (i : Fin 3) (x : R3) (hx : x≠0) :
    partialDeriv i (fun y : R3 => φ ‖y‖) x =
      deriv φ ‖x‖ * partialDeriv i (norm : R3→ℝ) x := by
  have hn := (contDiff_id.contDiffAt.norm ℝ hx : ContDiffAt ℝ 1 (norm : R3→ℝ) x).differentiableAt (by norm_num)
  have hp := (hφ ‖x‖).hasDerivAt.comp_hasFDerivAt x hn.hasFDerivAt
  change HasFDerivAt (fun y : R3 => φ ‖y‖) _ x at hp
  unfold partialDeriv
  rw [hp.fderiv]
  rfl

end MolecularGround
