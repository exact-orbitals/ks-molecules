module
public import MolecularGround.Analysis.ContinuumMomentTransform
open MeasureTheory Filter Set Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Exact finite geometric expansion of the Cauchy kernel, with the
remaining term retained to justify interchange with the ray integral. -/
theorem continuumMoment_geometric (q z : ℂ) (hq : q≠0) (hz : q-z≠0) (n : ℕ) :
    1/(q-z) = (∑ k∈Finset.range n,z^k/q^(k+1))+(z/q)^n/(q-z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    have he : (z/q)^(n+1)/(q-z) + z^n/q^(n+1) = (z/q)^n/(q-z) := by
      rw [pow_succ (z/q),pow_succ q,div_pow]
      field_simp [hq,hz]
      ring
    rw [←he]
    ring

theorem continuumMoment_term_integrable (q w : ℝ → ℂ) (R : ℝ) (hR : 0<R)
    (hq : ContinuousOn q (Ici R)) (hRad : ∀ r≥R,‖q r‖=r)
    (hw : MemLp w 2 (volume.restrict (Ioi R))) (n : ℕ) :
    IntegrableOn (fun r=>w r/q r^(n+1)) (Ioi R) := by
  let ν := volume.restrict (Ioi R)
  have hqM : AEStronglyMeasurable q ν := (hq.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hm : AEStronglyMeasurable (fun r=>w r/q r^(n+1)) ν :=
    hw.aestronglyMeasurable.div₀ (hqM.pow _)
  have hI := continuumMoment_inverseWeight_integrable R hR w hw
  apply (hI.const_mul (R^n)⁻¹).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrp := hR.trans hr
  rw [norm_div,norm_pow,hRad r hr.le,pow_succ]
  have he : ‖w r‖/(r^n*r)=(r^n)⁻¹*(‖w r‖/r) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (pow_pos hrp _) (pow_pos hR _)).2
    (pow_le_pow_left₀ hR.le hr.le _)) (div_nonneg (norm_nonneg _) hrp.le)

/-- Difference between the transform and the first n moments is bounded
by a geometric factor. -/
theorem continuumMoment_truncation_bound (q w : ℝ → ℂ) (R : ℝ) (hR : 0<R)
    (hq : ContinuousOn q (Ici R)) (hRad : ∀ r≥R,‖q r‖=r)
    (hw : MemLp w 2 (volume.restrict (Ioi R))) (z : ℂ) (hz : ‖z‖<R) (n : ℕ) :
    ‖continuumMomentTransform q w R z -
      (∑ k∈Finset.range n,z^k*(∫ r in Ioi R,w r/q r^(k+1)))‖ ≤
        (‖z‖/R)^n*(1-‖z‖/R)⁻¹*(∫ r in Ioi R,‖w r‖/r) := by
  let ν := volume.restrict (Ioi R)
  let α := ‖z‖/R
  let f := fun r=>w r/(q r-z)
  let T := fun k r=>z^k*(w r/q r^(k+1))
  let G := fun r=>(z/q r)^n*f r
  have hα : 0≤α := by unfold α;positivity
  have hα1 : α<1 := (div_lt_one hR).2 hz
  have hI := continuumMoment_inverseWeight_integrable R hR w hw
  have hqM : AEStronglyMeasurable q ν := (hq.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hMeas : AEStronglyMeasurable f ν := hw.aestronglyMeasurable.div₀ (hqM.sub aestronglyMeasurable_const)
  have hMeasG : AEStronglyMeasurable G ν :=
    ((aestronglyMeasurable_const.div₀ hqM).pow n).mul hMeas
  have hden (r : ℝ) (hr : r∈Ioi R) : (1-α)*r≤‖q r-z‖ := by
    have h := norm_sub_norm_le (q r) z
    rw [hRad r hr.le] at h
    have h' : ‖z‖≤α*r := (div_le_iff₀ hR).1 le_rfl |>.trans (mul_le_mul_of_nonneg_left hr.le hα)
    linarith
  have hdenp (r : ℝ) (hr : r∈Ioi R) : 0<‖q r-z‖ :=
    (mul_pos (sub_pos.2 hα1) (hR.trans hr)).trans_le (hden r hr)
  have hfB (r : ℝ) (hr : r∈Ioi R) : ‖f r‖≤(1-α)⁻¹*(‖w r‖/r) := by
    unfold f
    rw [norm_div]
    have h := div_le_div_of_nonneg_left (norm_nonneg (w r))
      (mul_pos (sub_pos.2 hα1) (hR.trans hr)) (hden r hr)
    exact h.trans_eq (by rw [div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv];ring)
  have hGbound (r : ℝ) (hr : r∈Ioi R) : ‖G r‖≤α^n*(1-α)⁻¹*(‖w r‖/r) := by
    unfold G
    rw [norm_mul,norm_pow,norm_div,hRad r hr.le]
    have h1 : ‖z‖/r≤α := div_le_div_of_nonneg_left (norm_nonneg _) hR hr.le
    have hp := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hR.trans hr).le) h1 n
    have hb := mul_le_mul hp (hfB r hr) (norm_nonneg _) (pow_nonneg hα _)
    nlinarith only [hb]
  have hfI : Integrable f ν := by
    apply (hI.const_mul (1-α)⁻¹).mono' hMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hfB r hr
  have hGI : Integrable G ν := by
    apply (hI.const_mul (α^n*(1-α)⁻¹)).mono' hMeasG
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hGbound r hr
  have hTI (k : ℕ) : Integrable (T k) ν := (continuumMoment_term_integrable q w R hR hq hRad hw k).const_mul _
  have hEq : f =ᵐ[ν] fun r=>(∑ k∈Finset.range n,T k r)+G r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hqr : q r≠0 := norm_ne_zero_iff.1 (by rw [hRad r hr.le];exact (hR.trans hr).ne')
    have hqz : q r-z≠0 := norm_ne_zero_iff.1 (hdenp r hr).ne'
    have h := congrArg (w r*·) (continuumMoment_geometric (q r) z hqr hqz n)
    simp only [mul_add,Finset.mul_sum] at h
    unfold f T G
    calc
      _ = w r*(1/(q r-z)) := by ring
      _ = _ := by
        rw [h]
        congr 1
        · apply Finset.sum_congr rfl
          intro k _
          ring
        · ring
  have hform : continuumMomentTransform q w R z -
      (∑ k∈Finset.range n,z^k*(∫ r in Ioi R,w r/q r^(k+1)))=∫ r,G r ∂ν := by
    unfold continuumMomentTransform
    change (∫ r,f r ∂ν)-_=_
    rw [integral_congr_ae hEq,integral_add (integrable_finsetSum _ (fun k _=>hTI k)) hGI,integral_finsetSum _ (fun k _=>hTI k)]
    simp only [T,integral_const_mul]
    abel
  rw [hform]
  apply (norm_integral_le_integral_norm G).trans
  have hbound := integral_mono_ae hGI.norm (hI.const_mul (α^n*(1-α)⁻¹))
    (ae_restrict_mem measurableSet_Ioi |>.mono (fun r hr=>hGbound r hr))
  rwa [integral_const_mul] at hbound

end MolecularGround
