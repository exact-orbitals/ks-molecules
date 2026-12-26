module
public import MolecularGround.Analysis.ContinuumMomentFubini
open MeasureTheory Set Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentTransform_circleIntegral (θ : ℝ → ℝ) (hθ : Continuous θ) (w : ℝ → ℂ)
    (R s : ℝ) (hR : 0<R) (hs : R ≤ s) (hw : MemLp w 2 (volume.restrict (Ioi R))) :
    (∮ z in C(0,s),continuumMomentTransform (continuumMomentRay θ) w R z) =
      -(2*Real.pi*Complex.I)*(∫ r in Ioo R s,w r) := by
  let μ := volume.restrict (Ioi R)
  let ν := volume.restrict (Ioc 0 (2*Real.pi))
  have hsp := hR.trans_le hs
  have hF := continuumMomentCircleIntegrand_integrable θ hθ w R s hR hs hw
  unfold circleIntegral
  rw [intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)]
  calc
    _ = ∫ t, ∫ r,continuumMomentCircleIntegrand θ w s (r,t) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with t
      rw [deriv_circleMap,smul_eq_mul]
      unfold continuumMomentTransform continuumMomentCircleIntegrand
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r=> by ring
    _ = ∫ r, ∫ t,continuumMomentCircleIntegrand θ w s (r,t) ∂ν ∂μ :=
      (integral_integral_swap (f:=fun r t=>continuumMomentCircleIntegrand θ w s (r,t)) hF).symm
    _ = ∫ r, if r<s then -(2*Real.pi*Complex.I)*w r else 0 ∂μ := by
      apply integral_congr_ae
      have hne : ∀ᵐ r : ℝ ∂μ,r≠s := by rw [ae_iff];simp [μ]
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=R)),hne] with r hr hrne
      have hn : ‖continuumMomentRay θ r‖=r := by
        unfold continuumMomentRay
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hR.trans hr).le,Complex.norm_exp_ofReal_mul_I,mul_one]
      have h := continuumMomentCircle_kernel (continuumMomentRay θ r) s hsp (by rwa [hn])
      rw [hn] at h
      unfold circleIntegral at h
      rw [intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)] at h
      have he : (∫ t,continuumMomentCircleIntegrand θ w s (r,t) ∂ν) =
          (∫ t,deriv (circleMap 0 s) t • (1/(continuumMomentRay θ r-circleMap 0 s t)) ∂ν)*w r := by
        rw [←integral_mul_const]
        apply integral_congr_ae
        filter_upwards with t
        unfold continuumMomentCircleIntegrand
        rw [deriv_circleMap,smul_eq_mul]
        ring
      rw [he,h]
      split <;> simp_all
    _ = _ := by
      have he : (fun r : ℝ=>if r<s then -(2*Real.pi*Complex.I)*w r else 0)=
          fun r => -(2*Real.pi*Complex.I)*(Iio s).indicator w r := by
        funext r
        by_cases hr : r<s <;> simp [hr]
      rw [he,integral_const_mul,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
      congr 1
      have he' : Iio s ∩ Ioi R=Ioo R s := by ext r;simp [and_comm]
      rw [he']

end MolecularGround
