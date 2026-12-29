module

public import MolecularGround.Fractional.TrimerCylinderConductance

/-! Vector-valued normal derivatives and the one-sided trace on a unit strip. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D) {f : R3 → OrbitalFactorSpace}

def frameCost (f : R3 → OrbitalFactorSpace) (x : R3) :=
  ∑ i, ‖partialDeriv i f x‖ ^ 2

def chartSlope (f : R3 → OrbitalFactorSpace) (u : DiskPlane) (t : ℝ) :=
  fderiv ℝ f (pairChart g (u,t)) g.mirrorUnitNormal

theorem chartSlope_bound (u : DiskPlane) (t : ℝ) :
    ‖chartSlope g f u t‖ ^ 2 ≤ frameCost f (pairChart g (u,t)) := by
  unfold chartSlope frameCost
  rw [fderiv_apply_eq_sum]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp_rw [norm_smul]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp only [Real.norm_eq_abs,sq_abs,← EuclideanSpace.real_norm_sq_eq,g.norm_mirrorUnitNormal,
    one_pow,one_mul,le_refl]

theorem chart_hasDerivAt (hf : ContDiff ℝ ∞ f) (u : DiskPlane) (t : ℝ) :
    HasDerivAt (fun s => f (pairChart g (u,s))) (chartSlope g f u t) t := by
  have h : HasDerivAt (fun s => pairChart g (u,s)) g.mirrorUnitNormal t := by
    simp_rw [pairChart,g.normalChart_apply]
    simpa only [one_smul,id_eq] using
      (((hasDerivAt_id t).smul_const g.mirrorUnitNormal).const_add
        (pairIso g (√D • u) : R3)).add_const ((1/2:ℝ) • (g.position 1 + g.position 2))
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h)

theorem continuous_frameCost (hf : ContDiff ℝ ∞ f) : Continuous (frameCost f) :=
  continuous_finsetSum _ fun i _ => (contDiff_partialDeriv hf i).continuous.norm.pow _

theorem continuous_pairChart : Continuous (pairChart g) := by
  unfold pairChart
  simp_rw [g.normalChart_apply]
  fun_prop

theorem continuous_chartSlope (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : BridgePlane => chartSlope g f p.1 p.2) :=
  ((hf.continuous_fderiv (by simp)).comp (continuous_pairChart g)).clm_apply continuous_const

theorem chart_integral (hf : ContDiff ℝ ∞ f) (u : DiskPlane) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioc a b, chartSlope g f u t) = f (pairChart g (u,b)) - f (pairChart g (u,a)) := by
  have hc : Continuous (chartSlope g f u) :=
    by
      have h : Continuous (fun t : ℝ => pairChart g (u,t)) := (continuous_pairChart g).comp (show Continuous (fun t : ℝ => (u,t)) by fun_prop)
      unfold chartSlope
      exact ((hf.continuous_fderiv (by simp)).comp h).clm_apply continuous_const
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => chart_hasDerivAt g hf u t)
    (hc.intervalIntegrable _ _)

set_option maxHeartbeats 750000 in
lemma chart_trace (hf : ContDiff ℝ ∞ f) (u : DiskPlane) (a : ℝ) (v : OrbitalFactorSpace) :
    ‖f (pairChart g (u,a)) - v‖^2 ≤
      ∫ t in Ioc a (a+1), 2*(‖f (pairChart g (u,t)) - v‖^2 + frameCost f (pairChart g (u,t))) := by
  let U (t : ℝ) := pairChart g (u,t)
  have hc : Continuous U := (continuous_pairChart g).comp (show Continuous (fun t : ℝ => (u,t)) by fun_prop)
  have hk : Continuous (fun t => frameCost f (U t)) := (continuous_frameCost hf).comp hc
  have hj : Continuous (fun t => ‖f (U t) - v‖^2) :=
    ((hf.continuous.comp hc).sub continuous_const).norm.pow _
  have hn : Continuous (chartSlope g f u) :=
    by
      have h : Continuous (fun t : ℝ => pairChart g (u,t)) := (continuous_pairChart g).comp (show Continuous (fun t : ℝ => (u,t)) by fun_prop)
      unfold chartSlope
      exact ((hf.continuous_fderiv (by simp)).comp h).clm_apply continuous_const
  have hpt : ∀ᵐ t ∂volume.restrict (Ioc a (a+1)), ‖f (U a)-v‖^2 ≤
      2 * (‖f (U t)-v‖^2 + ∫ s in Ioc a (a+1), frameCost f (U s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hi := sq_norm_integral_smul_le
      (integrable_const (μ := volume.restrict (Ioc a t)) (1 : ℝ)) hn.aestronglyMeasurable
      (by simpa only [abs_one,one_mul] using! ((hn.norm.pow 2).integrableOn_Ioc (μ := volume) (a := a) (b := t)))
    have h := hi.2
    simp only [abs_one,one_smul,one_mul,setIntegral_const,smul_eq_mul,mul_one,
      chart_integral g hf u ht.1.le,Real.volume_real_Ioc_of_le ht.1.le] at h
    have h₁ := mul_le_of_le_one_left
      (show 0 ≤ ∫ s in Ioc a t, ‖chartSlope g f u s‖^2 from integral_nonneg fun _ => sq_nonneg _)
      (show t-a ≤ 1 by linarith [ht.2])
    have h₂ := integral_mono ((hn.norm.pow 2).integrableOn_Ioc (μ := volume) (a := a) (b := t))
      (hk.integrableOn_Ioc (μ := volume)) (chartSlope_bound g (f := f) u)
    have h₃ := setIntegral_mono_set (hk.integrableOn_Ioc (μ := volume) (a := a) (b := a+1))
      (ae_of_all _ fun x => Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (‖partialDeriv i f (U x)‖))
      (ae_of_all _ fun _ => fun hs => Ioc_subset_Ioc (le_refl a) ht.2 hs)
    have h₄ : ‖f (U t)-f (U a)‖^2 ≤ ∫ s in Ioc a (a+1), frameCost f (U s) :=
      h.trans (h₁.trans (h₂.trans h₃))
    have h₅ := norm_sub_le_norm_sub_add_norm_sub (f (U a)) (f (U t)) v
    rw [norm_sub_rev (f (U a)) (f (U t))] at h₅
    nlinarith [norm_nonneg (f (U a)-v),sq_nonneg (‖f (U t)-f (U a)‖-‖f (U t)-v‖)]
  have h := integral_mono_ae (integrable_const _)
    ((hj.integrableOn_Ioc.add (integrable_const _)).const_mul 2) hpt
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hj.integrableOn_Ioc (integrable_const _)] at h
  change _ ≤ ∫ t in Ioc a (a+1), 2 * (‖f (U t)-v‖^2 + frameCost f (U t))
  rw [integral_const_mul,integral_add hj.integrableOn_Ioc hk.integrableOn_Ioc]
  simpa [setIntegral_const,Real.volume_real_Ioc_of_le (show a ≤ a+1 by linarith),U] using h

end MolecularGround.Fractional.Trimer
