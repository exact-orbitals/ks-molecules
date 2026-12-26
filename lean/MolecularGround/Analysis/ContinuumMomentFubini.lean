module
public import MolecularGround.Analysis.ContinuumMomentJointIntegrability
open MeasureTheory Set Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumMomentCircleIntegrand (θ : ℝ → ℝ) (w : ℝ → ℂ) (s : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Complex.I*circleMap 0 s p.2)*w p.1/(continuumMomentRay θ p.1-circleMap 0 s p.2)

theorem continuumMomentCircleIntegrand_norm (θ : ℝ → ℝ) (w : ℝ → ℂ) (s r t : ℝ) (hs : 0<s) :
    ‖continuumMomentCircleIntegrand θ w s (r,t)‖=s*‖w r‖*continuumMomentCircleNorm r s (θ r) t := by
  unfold continuumMomentCircleIntegrand continuumMomentCircleNorm continuumMomentRay
  rw [norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul]
  rw [circleMap_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,Complex.norm_exp_ofReal_mul_I,mul_one,←div_eq_mul_inv]

theorem continuumMomentCircleIntegrand_measurable (θ : ℝ → ℝ) (hθ : Continuous θ) (w : ℝ → ℂ)
    (R s : ℝ) (hw : MemLp w 2 (volume.restrict (Ioi R))) :
    AEStronglyMeasurable (continuumMomentCircleIntegrand θ w s)
      ((volume.restrict (Ioi R)).prod (volume.restrict (Ioc 0 (2*Real.pi)))) := by
  have hC : Continuous (fun p : ℝ×ℝ=>circleMap 0 s p.2) := (continuous_circleMap 0 s).comp continuous_snd
  have hQ : Continuous (fun p : ℝ×ℝ=>continuumMomentRay θ p.1) :=
    (continuumMomentRay_continuous θ hθ).comp continuous_fst
  exact ((continuous_const.mul hC).aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_fst).div₀
    (hQ.sub hC).aestronglyMeasurable

theorem continuumMomentCircleIntegrand_integrable (θ : ℝ → ℝ) (hθ : Continuous θ) (w : ℝ → ℂ)
    (R s : ℝ) (hR : 0<R) (hs : R ≤ s) (hw : MemLp w 2 (volume.restrict (Ioi R))) :
    Integrable (continuumMomentCircleIntegrand θ w s)
      ((volume.restrict (Ioi R)).prod (volume.restrict (Ioc 0 (2*Real.pi)))) := by
  let μ := volume.restrict (Ioi R)
  let ν := volume.restrict (Ioc 0 (2*Real.pi))
  have hsp := hR.trans_le hs
  have hMeas := continuumMomentCircleIntegrand_measurable θ hθ w R s hw
  have hne : ∀ᵐ r : ℝ ∂μ,r≠s := by rw [ae_iff];simp [μ]
  have hSlice : ∀ᵐ r : ℝ ∂μ,Integrable (fun t=>continuumMomentCircleIntegrand θ w s (r,t)) ν := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=R)),hne] with r hr hrne
    have hC : Continuous (circleMap 0 s) := continuous_circleMap 0 s
    have hDen : ∀ t,continuumMomentRay θ r-circleMap 0 s t≠0 := by
      intro t ht
      have hg := continuumMomentCircle_radial_gap r s (θ r) t (hR.trans hr).le hsp.le
      rw [circleMap_zero] at ht
      unfold continuumMomentRay at ht

      rw [ht,norm_zero] at hg
      exact hrne (sub_eq_zero.mp (abs_nonpos_iff.mp hg))
    have hc : Continuous (fun t=> continuumMomentCircleIntegrand θ w s (r,t)) := by
      unfold continuumMomentCircleIntegrand
      exact
      ((continuous_const (y:=Complex.I)).mul hC |>.mul (continuous_const (y:=w r))).div ((continuous_const (y:=continuumMomentRay θ r)).sub hC) hDen
    exact hc.integrableOn_Ioc
  apply (integrable_prod_iff hMeas).2
  refine ⟨hSlice,?_⟩
  let K := ∫ t in Ioc (-Real.pi) Real.pi,(s*|t|/Real.pi)^(-3/4:ℝ)
  have hK : 0≤K := integral_nonneg fun _=>Real.rpow_nonneg (div_nonneg (mul_nonneg hsp.le (abs_nonneg _)) Real.pi_pos.le) _
  let H := fun r=>∫ t,‖continuumMomentCircleIntegrand θ w s (r,t)‖ ∂ν
  have hH : AEStronglyMeasurable H μ := hMeas.norm.integral_prod_right'
  have hHn : ∀ r, 0 ≤ H r := fun _=>integral_nonneg fun _=>norm_nonneg _
  have hEq : ∀ r, H r = s*‖w r‖*(∫ t in Ioc 0 (2*Real.pi),continuumMomentCircleNorm r s (θ r) t) := by
    intro r
    unfold H
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t=>continuumMomentCircleIntegrand_norm θ w s r t hsp
  have hNear : IntegrableOn H (Ioc R (2*s)) := by
    have hi := continuumMoment_nearWeight_integrable R s (2*s) (by linarith) w hw
    have hi' := hi.const_mul (s*K)
    apply hi'.mono' (hH.mono_measure (Measure.restrict_mono (show Ioc R (2*s)⊆Ioi R from fun _ h=>h.1) le_rfl))
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=R) (b:=2*s)),hne.filter_mono (ae_mono (Measure.restrict_mono (show Ioc R (2*s)⊆Ioi R from fun _ h=>h.1) le_rfl))] with r hr hrne
    rw [Real.norm_of_nonneg (hHn r),hEq]
    have hb := continuumMomentCircleNorm_angular_bound r s (θ r) (hR.trans hr.1).le hsp hrne
    calc
      _ ≤ s*‖w r‖*(|r-s|^(-1/4:ℝ)*K) := mul_le_mul_of_nonneg_left hb (mul_nonneg hsp.le (norm_nonneg _))
      _ = _ := by dsimp [K];ring
  have hFar : IntegrableOn H (Ioi (2*s)) := by
    have hi := continuumMoment_inverseWeight_integrable R hR w hw
    have hi' := (hi.mono_set (Ioi_subset_Ioi (by linarith : R≤2*s))).const_mul (s*4*Real.pi)
    apply hi'.mono' (hH.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (by linarith : R≤2*s)) le_rfl))
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=2*s))] with r hr
    rw [Real.norm_of_nonneg (hHn r),hEq]
    calc
      _ ≤ s*‖w r‖*(4*Real.pi/r) := mul_le_mul_of_nonneg_left (continuumMomentCircleNorm_tail_bound r s (θ r) hsp hr.le) (mul_nonneg hsp.le (norm_nonneg _))
      _ = _ := by ring
  have hAll := hNear.union hFar
  have hSet : Ioc R (2*s)∪Ioi (2*s)=Ioi R := by
    ext r
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      by_cases hh : r≤2*s
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr (lt_of_not_ge hh)
  rw [hSet] at hAll
  exact hAll

end MolecularGround
