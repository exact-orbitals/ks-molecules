module
public import MolecularGround.Analysis.ContinuumRealDistortionSubstitution
public import MolecularGround.Analysis.ContinuumTransformAnalytic
open MeasureTheory Filter Set Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- The powers on an unbounded radial arc are paired against an L² field.
The first inverse radial weight is already integrable by Young's inequality. -/
theorem continuumMoment_inverseWeight_integrable (R : ℝ) (hR : 0<R) (w : ℝ → ℂ)
    (hw : MemLp w 2 (volume.restrict (Ioi R))) :
    IntegrableOn (fun r=>‖w r‖/r) (Ioi R) := by
  have hi : IntegrableOn (fun r : ℝ=>r⁻¹^2) (Ioi R) := by
    have h := integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hR
    apply h.congr_fun _ measurableSet_Ioi
    intro r hr
    change r^(-2:ℝ)=r⁻¹^2
    rw [show (-2:ℝ)=-(2:ℝ) by norm_num,Real.rpow_neg (hR.trans hr).le]
    rw [Real.rpow_two,inv_pow]
  have h := (hw.integrable_norm_pow two_ne_zero).add hi
  have hm : AEStronglyMeasurable (fun r=>‖w r‖/r) (volume.restrict (Ioi R)) := hw.norm.aestronglyMeasurable.div₀ measurable_id.aestronglyMeasurable
  change Integrable (fun r => ‖w r‖/r) (volume.restrict (Ioi R))
  apply (h.const_mul (1/2:ℝ)).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrp := hR.trans hr
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg (w r)) hrp.le)]
  have hsq := sq_nonneg (‖w r‖-r⁻¹)
  change ‖w r‖ / r ≤ (1/2:ℝ)*(‖w r‖^2+r⁻¹^2)
  rw [div_eq_mul_inv]
  nlinarith only [hsq]

def continuumMomentArc (q : ℝ → ℂ) (R : ℝ) : Set ℂ := q '' Ici R

def continuumMomentTransform (q w : ℝ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ∫ r in Ioi R,w r/(q r-z)

/-- A point outside a radial arc has a uniform positive gap from it. The
finite initial segment is compact and the tail escapes by |q(r)|=r. -/
theorem continuumMomentArc_gap (q : ℝ → ℂ) (R : ℝ) (hR : 0<R)
    (hq : ContinuousOn q (Ici R)) (hRad : ∀ r≥R,‖q r‖=r)
    (z : ℂ) (hz : z∉continuumMomentArc q R) :
    ∃ δ>0,∀ r≥R,δ≤‖q r-z‖ := by
  let L := max R (‖z‖+1)
  have hL : R≤L := le_max_left _ _
  let K := q '' Icc R L
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hq.mono (fun _ hx=>hx.1))
  have hzK : z∈Kᶜ := by
    rintro ⟨r,hr,rfl⟩
    exact hz ⟨r,hr.1,rfl⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z hzK
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro r hr
  by_cases hrL : r≤L
  · have hg : δ≤‖q r-z‖ := by
      by_contra! h
      have hp : q r∈ball z δ := by simpa [mem_ball,dist_eq_norm] using h
      exact (hball hp) ⟨r,⟨hr,hrL⟩,rfl⟩
    exact (min_le_left _ _).trans hg
  · have h : ‖q r‖-‖z‖≤‖q r-z‖ := norm_sub_norm_le _ _
    rw [hRad r hr] at h
    have hL' : ‖z‖+1≤L := le_max_right _ _
    exact (min_le_right _ _).trans (by linarith)

theorem continuumMomentArc_compl_open (q : ℝ → ℂ) (R : ℝ) (hR : 0<R)
    (hq : ContinuousOn q (Ici R)) (hRad : ∀ r≥R,‖q r‖=r) :
    IsOpen (continuumMomentArc q R)ᶜ := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨δ,hδ,hgap⟩ := continuumMomentArc_gap q R hR hq hRad z hz
  refine ⟨δ,hδ,?_⟩
  intro y hy
  rintro ⟨r,hr,rfl⟩
  have h : ‖q r-z‖<δ := by simpa [mem_ball,dist_eq_norm] using hy
  exact (not_lt_of_ge (hgap r hr)) h

/-- Uniform local inverse denominator bound with radial decay. -/
theorem continuumMomentArc_local_kernel (q : ℝ → ℂ) (R : ℝ) (hR : 0<R)
    (hq : ContinuousOn q (Ici R)) (hRad : ∀ r≥R,‖q r‖=r)
    (z : ℂ) (hz : z∉continuumMomentArc q R) :
    ∃ δ>0,∃ C>0,∀ y∈ball z δ,∀ r≥R,δ≤‖q r-y‖ ∧ r/‖q r-y‖≤C := by
  obtain ⟨d,hd,hgap⟩ := continuumMomentArc_gap q R hR hq hRad z hz
  let δ := min (d/2) 1
  have hδ : 0<δ := lt_min (by positivity) zero_lt_one
  let C := max 2 (2*(‖z‖+1)/δ)
  have hC : 0<C := zero_lt_two.trans_le (le_max_left _ _)
  refine ⟨δ,hδ,C,hC,?_⟩
  intro y hy r hr
  have hy' : ‖y-z‖<δ := by simpa [mem_ball,dist_eq_norm] using hy
  have hδd : δ≤d/2 := min_le_left _ _
  have hδ1 : δ≤1 := min_le_right _ _
  have h1 := norm_add_le (q r-y) (y-z)
  rw [sub_add_sub_cancel] at h1
  have hg : δ≤‖q r-y‖ := by linarith [hgap r hr]
  refine ⟨hg,?_⟩
  by_cases hr' : r≤2*(‖z‖+1)
  · have hh : r*δ ≤ 2*(‖z‖+1)*‖q r-y‖ :=
      (mul_le_mul_of_nonneg_right hr' hδ.le).trans (mul_le_mul_of_nonneg_left hg (by positivity))
    exact ((div_le_div_iff₀ (hδ.trans_le hg) hδ).2 hh).trans (le_max_right _ _)
  · have hyB : ‖y‖≤‖z‖+1 := by
      have h := norm_add_le (y-z) z
      rw [sub_add_cancel] at h
      linarith
    have hD := norm_sub_norm_le (q r) y
    rw [hRad r hr] at hD
    have hd2 : r/2≤‖q r-y‖ := by linarith
    exact ((div_le_iff₀ (hδ.trans_le hg)).2 (by linarith)).trans (le_max_left _ _)

/-- Holomorphy of the Cauchy transform of an L² field on the
unbounded radial arc. -/
theorem continuumMomentTransform_hasDerivAt (q w : ℝ → ℂ) (R : ℝ) (hR : 0<R)
    (hq : ContinuousOn q (Ici R)) (hRad : ∀ r≥R,‖q r‖=r)
    (hw : MemLp w 2 (volume.restrict (Ioi R))) (z : ℂ) (hz : z∉continuumMomentArc q R) :
    HasDerivAt (continuumMomentTransform q w R)
      (∫ r in Ioi R,w r/(q r-z)^2) z := by
  obtain ⟨δ,hδ,C,hC,hb⟩ := continuumMomentArc_local_kernel q R hR hq hRad z hz
  let ν := volume.restrict (Ioi R)
  have hae : ∀ᵐ r ∂ν,r∈Ioi R := ae_restrict_mem measurableSet_Ioi
  have hqM : AEStronglyMeasurable q ν := (hq.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hwM := hw.aestronglyMeasurable
  have hmeas (y : ℂ) : AEStronglyMeasurable (fun r=>w r/(q r-y)) ν := hwM.div₀ (hqM.sub aestronglyMeasurable_const)
  have hmeas' : AEStronglyMeasurable (fun r=>w r/(q r-z)^2) ν := hwM.div₀ ((hqM.sub aestronglyMeasurable_const).pow 2)
  have hI := continuumMoment_inverseWeight_integrable R hR w hw
  have hfi : Integrable (fun r=>w r/(q r-z)) ν := by
    apply (hI.const_mul C).mono' (hmeas z)
    filter_upwards [hae] with r hr
    obtain ⟨hg,hk⟩ := hb z (mem_ball_self hδ) r hr.le
    rw [norm_div]
    have hrp := hR.trans hr
    have h' := (div_le_iff₀ (hδ.trans_le hg)).1 hk
    apply (div_le_iff₀ (hδ.trans_le hg)).2
    change ‖w r‖ ≤ C*(‖w r‖/r)*‖q r-z‖
    have h'' := mul_le_mul_of_nonneg_right h' (div_nonneg (norm_nonneg (w r)) hrp.le)
    field_simp at h'' ⊢
    nlinarith only [h'']
  have hd (r : ℝ) (hr : r∈Ioi R) (y : ℂ) (hy : y∈ball z δ) :
      ‖w r/(q r-y)^2‖≤(C/δ)*(‖w r‖/r) := by
    obtain ⟨hg,hk⟩ := hb y hy r hr.le
    have hqpos := hδ.trans_le hg
    have hrp := hR.trans hr
    have hh : r≤C*‖q r-y‖ := (div_le_iff₀ hqpos).1 hk
    have hn : δ*r ≤ C*‖q r-y‖^2 :=
      calc
        _ ≤ δ*(C*‖q r-y‖) := mul_le_mul_of_nonneg_left hh hδ.le
        _ ≤ ‖q r-y‖*(C*‖q r-y‖) := mul_le_mul_of_nonneg_right hg (by positivity)
        _ = _ := by ring
    rw [norm_div,norm_pow]
    rw [show C/δ*(‖w r‖/r)=C*‖w r‖/(δ*r) by ring]
    apply (div_le_div_iff₀ (sq_pos_of_pos hqpos) (mul_pos hδ hrp)).2
    have h := mul_le_mul_of_nonneg_left hn (norm_nonneg (w r))
    nlinarith only [h]
  have hbound : ∀ᵐ r ∂ν,∀ y∈ball z δ,‖w r/(q r-y)^2‖≤(C/δ)*(‖w r‖/r) :=
    hae.mono fun r hr y hy=>hd r hr y hy
  have hder : ∀ᵐ r ∂ν,∀ y∈ball z δ,HasDerivAt (fun y=>w r/(q r-y)) (w r/(q r-y)^2) y := by
    filter_upwards [hae] with r hr y hy
    have hne : q r-y≠0 := norm_ne_zero_iff.1 (hδ.trans_le (hb y hy r hr.le).1).ne'
    have h := ((hasDerivAt_id y).const_sub (q r)).inv hne
    have hh := h.const_mul (w r)
    convert hh using 1 <;> simp [div_eq_mul_inv]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hδ)
      (Eventually.of_forall hmeas) hfi hmeas' hbound (hI.const_mul (C/δ)) hder).2

theorem continuumMomentTransform_analytic (q w : ℝ → ℂ) (R : ℝ) (hR : 0<R)
    (hq : ContinuousOn q (Ici R)) (hRad : ∀ r≥R,‖q r‖=r)
    (hw : MemLp w 2 (volume.restrict (Ioi R))) :
    AnalyticOnNhd ℂ (continuumMomentTransform q w R) (continuumMomentArc q R)ᶜ := by
  apply DifferentiableOn.analyticOnNhd _ (continuumMomentArc_compl_open q R hR hq hRad)
  intro z hz
  exact (continuumMomentTransform_hasDerivAt q w R hR hq hRad hw z hz).differentiableAt.differentiableWithinAt

end MolecularGround
