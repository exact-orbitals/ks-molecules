module
public import MolecularGround.Analysis.ContinuumMomentExtraction
open MeasureTheory Set Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMoment_circle_shift (F : ℂ → ℂ) (s a : ℝ) :
    (∮ z in C(0,s),F z) = ∫ t in Ioc 0 (2*Real.pi),(circleMap 0 s (a+t)*Complex.I)*F (circleMap 0 s (a+t)) := by
  let f := fun t : ℝ => (circleMap 0 s t*Complex.I)*F (circleMap 0 s t)
  have hp : Function.Periodic f (2*Real.pi) := by
    intro t
    have he : circleMap 0 s (t+2*Real.pi)=circleMap 0 s t := by
      rw [circleMap_zero,circleMap_zero,Complex.ofReal_add,add_mul,Complex.exp_add]
      have h : Complex.exp (((2*Real.pi:ℝ):ℂ)*Complex.I)=1 := by
        push_cast
        rw [Complex.exp_two_pi_mul_I]
      rw [h,mul_one]
    unfold f
    rw [he]
  unfold circleIntegral
  have he : (fun t=>deriv (circleMap 0 s) t • F (circleMap 0 s t))=f := by
    funext t
    rw [deriv_circleMap,smul_eq_mul]
  rw [he,show (0:ℝ)=0 by rfl]
  have h := hp.intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  have hshift := intervalIntegral.integral_comp_add_left (a:=0) (b:=2*Real.pi) f a
  rw [add_zero] at hshift
  rw [←hshift] at h
  rw [h,intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)]

theorem continuumMoment_cumulative_eq (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁)
    (w₀ w₁ : ℝ → ℂ) (R : ℝ) (hR : 0<R) (hθ : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioi R))) (hw₁ : MemLp w₁ 2 (volume.restrict (Ioi R)))
    (hMom : ∀ m : ℕ,0 < m → (∫ r in Ioi R,w₀ r/(continuumMomentRay θ₀ r)^m)=(∫ r in Ioi R,w₁ r/(continuumMomentRay θ₁ r)^m))
    (s : ℝ) (hs : R ≤ s) (hShare : continuumMomentRay θ₀ s=continuumMomentRay θ₁ s) :
    (∫ r in Ioo R s,w₀ r) = ∫ r in Ioo R s,w₁ r := by
  have hC : (∮ z in C(0,s),continuumMomentTransform (continuumMomentRay θ₀) w₀ R z)=
      (∮ z in C(0,s),continuumMomentTransform (continuumMomentRay θ₁) w₁ R z) := by
    rw [continuumMoment_circle_shift _ s (θ₀ s),continuumMoment_circle_shift _ s (θ₀ s)]
    apply integral_congr_ae
    have hne : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2*Real.pi)),t≠2*Real.pi := by rw [ae_iff];simp
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=2*Real.pi)),hne] with t ht htne
    rw [continuumMomentTransform_eq_shared_circle θ₀ θ₁ hθ₀ hθ₁ w₀ w₁ R hR hθ hw₀ hw₁ hMom s hs hShare t ht.1 (lt_of_le_of_ne ht.2 htne)]
  rw [continuumMomentTransform_circleIntegral θ₀ hθ₀ w₀ R s hR hs hw₀,
      continuumMomentTransform_circleIntegral θ₁ hθ₁ w₁ R s hR hs hw₁] at hC
  exact mul_left_cancel₀ (by exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)) hC

end MolecularGround
