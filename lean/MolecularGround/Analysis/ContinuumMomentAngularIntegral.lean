module
public import MolecularGround.Analysis.ContinuumMomentPowerIntegrability
open MeasureTheory Set Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumMomentCircleNorm (r s a t : ℝ) : ℝ :=
  ‖(r:ℂ)*Complex.exp ((a:ℂ)*Complex.I)-circleMap 0 s t‖⁻¹

theorem continuumMomentCircleNorm_continuous (r s a : ℝ) (hr : 0≤r) (hs : 0<s) (hne : r≠s) :
    Continuous (continuumMomentCircleNorm r s a) := by
  apply Continuous.inv₀ (continuous_const.sub (continuous_circleMap 0 s)).norm
  intro t ht
  have hg := continuumMomentCircle_radial_gap r s a t hr hs.le
  change ‖(r:ℂ)*Complex.exp ((a:ℂ)*Complex.I)-circleMap 0 s t‖=0 at ht
  rw [circleMap_zero] at ht
  rw [ht] at hg
  exact hne (sub_eq_zero.mp (abs_nonpos_iff.mp hg))

theorem continuumMomentCircleNorm_periodic (r s a : ℝ) :
    Function.Periodic (continuumMomentCircleNorm r s a) (2*Real.pi) := by
  intro t
  unfold continuumMomentCircleNorm
  rw [circleMap_zero,circleMap_zero,Complex.ofReal_add,add_mul,Complex.exp_add]
  have h : Complex.exp (((2*Real.pi:ℝ):ℂ)*Complex.I)=1 := by
    push_cast
    rw [Complex.exp_two_pi_mul_I]
  rw [h,mul_one]

theorem continuumMomentCircleNorm_shift (r s a t : ℝ) :
    continuumMomentCircleNorm r s a (t+a) = ‖(r:ℂ)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖⁻¹ := by
  unfold continuumMomentCircleNorm
  rw [circleMap_zero,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [show (r:ℂ)*Complex.exp ((a:ℂ)*Complex.I)-(s:ℂ)*(Complex.exp ((t:ℂ)*Complex.I)*Complex.exp ((a:ℂ)*Complex.I))=
      ((r:ℂ)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I))*Complex.exp ((a:ℂ)*Complex.I) by ring]
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem continuumMomentCircleNorm_angular_bound (r s a : ℝ) (hr : 0≤r) (hs : 0<s) (hne : r≠s) :
    (∫ t in Ioc 0 (2*Real.pi),continuumMomentCircleNorm r s a t) ≤
      |r-s|^(-1/4:ℝ)*(∫ t in Ioc (-Real.pi) Real.pi,(s*|t|/Real.pi)^(-3/4:ℝ)) := by
  have hp := continuumMomentCircleNorm_periodic r s a
  have hper := hp.intervalIntegral_add_eq 0 (-Real.pi+a)
  rw [zero_add,show -Real.pi+a+2*Real.pi=Real.pi+a by ring] at hper
  rw [←intervalIntegral.integral_comp_add_right] at hper
  rw [intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi),intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)] at hper
  rw [hper,←integral_const_mul]
  apply integral_mono_ae
  · exact ((continuumMomentCircleNorm_continuous r s a hr hs hne).comp (continuous_id.add continuous_const)).integrableOn_Ioc
  · have h := continuumMoment_scaledAbsRpow_integrable (-Real.pi) Real.pi (s/Real.pi) (-3/4) (div_pos hs Real.pi_pos) (by norm_num)
    have h' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)).mp h
    apply IntegrableOn.congr_fun (h'.const_mul (|r-s|^(-1/4:ℝ))) _ measurableSet_Ioc
    intro t ht
    change |r-s|^(-1/4:ℝ)*(s/Real.pi*|t|)^(-3/4:ℝ)=_
    rw [show s/Real.pi*|t|=s*|t|/Real.pi by ring]
  · have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (-Real.pi) Real.pi), t≠0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,he] with t ht ht0
    rw [continuumMomentCircleNorm_shift]
    exact continuumMomentCircle_inverse_bound r s t hr hs hne (abs_le.mpr ⟨ht.1.le,ht.2⟩) ht0

end MolecularGround
