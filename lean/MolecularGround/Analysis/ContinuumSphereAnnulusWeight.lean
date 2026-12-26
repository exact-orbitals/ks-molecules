module

public import MolecularGround.Analysis.ScalarFlatPolar
public import MolecularGround.Analysis.ScalarSphereSlice

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology ENNReal

@[expose] public noncomputable section
namespace MolecularGround

/-- Fixed smooth radial annulus test, equal to one on [1,2] and zero
near the origin. A larger cutoff equals one around its whole support. -/
def continuumAnnulusProfile (r : ℝ) : ℝ := Real.smoothTransition (2*r-1)*Real.smoothTransition (4-r)
def continuumAnnulusOuterProfile (r : ℝ) : ℝ := Real.smoothTransition (8*r-1)*Real.smoothTransition (6-r)

theorem continuumAnnulusProfile_nonneg (r : ℝ) : 0≤continuumAnnulusProfile r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
theorem continuumAnnulusProfile_le_one (r : ℝ) : continuumAnnulusProfile r≤1 := by
  unfold continuumAnnulusProfile
  calc
    _ ≤ 1*Real.smoothTransition (4-r) := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    _ ≤ 1 := by simpa using Real.smoothTransition.le_one (4-r)
theorem continuumAnnulusProfile_one (r : ℝ) (h1 : 1≤r) (h2 : r≤2) : continuumAnnulusProfile r=1 := by
  unfold continuumAnnulusProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith),Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem continuumAnnulusProfile_zero (r : ℝ) (h : r≤1/2 ∨ 4≤r) : continuumAnnulusProfile r=0 := by
  unfold continuumAnnulusProfile
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (show 2*r-1 ≤ 0 by linarith),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show 4-r ≤ 0 by linarith),mul_zero]

theorem continuumAnnulusOuterProfile_one (r : ℝ) (h1 : 1/4≤r) (h2 : r≤5) : continuumAnnulusOuterProfile r=1 := by
  unfold continuumAnnulusOuterProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith),Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem continuumAnnulusOuterProfile_zero (r : ℝ) (h : r≤1/8 ∨ 6≤r) : continuumAnnulusOuterProfile r=0 := by
  unfold continuumAnnulusOuterProfile
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (show 8*r-1 ≤ 0 by linarith),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show 6-r ≤ 0 by linarith),mul_zero]

/-- Generic profile smoothness across the origin because it is flat zero
on a neighborhood there. -/
theorem continuumRadialFlatProfile_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (δ : ℝ) (hδ : 0<δ) (hflat : ∀ r<δ,p r=0) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ ι => p ‖x‖) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x=0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:EuclideanSpace ℝ ι) hδ] with y hy
    exact hflat ‖y‖ (by simpa [mem_ball,dist_zero_right] using hy)
  · exact hp.contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem continuumAnnulusProfile_smooth : ContDiff ℝ ∞ continuumAnnulusProfile := by
  unfold continuumAnnulusProfile
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
theorem continuumAnnulusOuterProfile_smooth : ContDiff ℝ ∞ continuumAnnulusOuterProfile := by
  unfold continuumAnnulusOuterProfile
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem continuumAnnulusTest {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsTest (fun x : EuclideanSpace ℝ ι => continuumAnnulusProfile ‖x‖) := by
  refine ⟨continuumRadialFlatProfile_contDiff _ continuumAnnulusProfile_smooth (1/2) (by norm_num)
    (fun r hr => continuumAnnulusProfile_zero r (.inl hr.le)),?_⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0:EuclideanSpace ℝ ι) 4)
  intro x hx
  have h4 : 4≤‖x‖ := by
    have h : ¬‖x‖ ≤ 4 := by simpa [mem_closedBall,dist_zero_right] using hx
    exact (lt_of_not_ge h).le
  exact continuumAnnulusProfile_zero ‖x‖ (.inr h4)

theorem continuumAnnulusOuterTest {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsTest (fun x : EuclideanSpace ℝ ι => continuumAnnulusOuterProfile ‖x‖) := by
  refine ⟨continuumRadialFlatProfile_contDiff _ continuumAnnulusOuterProfile_smooth (1/8) (by norm_num)
    (fun r hr => continuumAnnulusOuterProfile_zero r (.inl hr.le)),?_⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0:EuclideanSpace ℝ ι) 6)
  intro x hx
  have h6 : 6≤‖x‖ := by
    have h : ¬‖x‖ ≤ 6 := by simpa [mem_closedBall,dist_zero_right] using hx
    exact (lt_of_not_ge h).le
  exact continuumAnnulusOuterProfile_zero ‖x‖ (.inr h6)

theorem continuumAnnulus_support (ι : Type*) [Fintype ι] [DecidableEq ι] :
    tsupport (fun x : EuclideanSpace ℝ ι => continuumAnnulusProfile ‖x‖)⊆{x | 1/2≤‖x‖ ∧ ‖x‖≤4} := by
  apply closure_minimal
  · intro x hx
    have hne : continuumAnnulusProfile ‖x‖ ≠ 0 := hx
    constructor
    · by_contra! h
      exact hne (continuumAnnulusProfile_zero _ (.inl h.le))
    · by_contra! h
      exact hne (continuumAnnulusProfile_zero _ (.inr h.le))
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem continuumAnnulus_rotation_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (hx : x≠0) (i j : ι) :
    angularRotation i j (fun y => continuumAnnulusProfile ‖y‖) x=0 := by
  rw [angularRotation_eq_fderiv]
  have hn := (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ ι => ‖y‖) x).differentiableAt (by norm_num)
  have h := (continuumAnnulusProfile_smooth.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x hn.hasFDerivAt
  change fderiv ℝ (continuumAnnulusProfile ∘ fun y : EuclideanSpace ℝ ι => ‖y‖) x _=0
  rw [h.fderiv,smul_apply,←angularRotation_eq_fderiv,angularRotation_norm_at hx,smul_zero]

/-- The chosen smooth radial weight has a strictly positive physical
radial factor, by comparison with the exact half-open [1,2) annulus. -/
theorem continuumAnnulusProfile_factor_pos (k : ℕ) :
    0<∫ r : ScalarRadius, continuumAnnulusProfile (r:ℝ) ∂Measure.volumeIoiPow k := by
  let μ := Measure.volumeIoiPow k
  let t : ScalarRadius := ⟨5,by norm_num⟩
  let K := Iio t
  have hK : MeasurableSet K := measurableSet_Iio
  have hfin : μ K≠⊤ := by
    unfold μ K
    rw [Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top
  have hI : Integrable (K.indicator (fun _ : ScalarRadius => (1:ℝ))) μ := (integrableOn_const hfin).integrable_indicator hK
  have hP : Integrable (fun r : ScalarRadius => continuumAnnulusProfile (r:ℝ)) μ := by
    apply hI.mono' (continuumAnnulusProfile_smooth.continuous.comp continuous_subtype_val).aestronglyMeasurable
    filter_upwards [] with r
    change ‖continuumAnnulusProfile (r:ℝ)‖ ≤ _
    by_cases hr : r∈K
    · rw [Set.indicator_of_mem hr,Real.norm_of_nonneg (continuumAnnulusProfile_nonneg _)]
      exact continuumAnnulusProfile_le_one _
    · have hr' : 4≤(r:ℝ) := by
        change ¬r<t at hr
        have hh : (5:ℝ)≤(r:ℝ) := by exact_mod_cast le_of_not_gt hr
        linarith
      rw [Set.indicator_of_notMem hr,continuumAnnulusProfile_zero _ (.inr hr'),norm_zero]
  let p : ScalarRadius → ℝ := fun r => if (1:ℝ)≤(r:ℝ) ∧ (r:ℝ)<2 then 1 else 0
  have hp : Integrable p μ := by
    apply hI.mono' (Measurable.ite (measurableSet_le measurable_const measurable_subtype_coe |>.inter
      (measurableSet_lt measurable_subtype_coe measurable_const)) measurable_const measurable_const).aestronglyMeasurable
    filter_upwards [] with r
    by_cases hr : (1:ℝ)≤(r:ℝ) ∧ (r:ℝ)<2
    · have hk : r∈K := by change r<t;exact_mod_cast hr.2.trans (by norm_num : (2:ℝ)<5)
      simp [hr,Set.indicator_of_mem hk]
    · by_cases hk : r∈K <;> simp [hr,hk]
  have hle : ∫ r,p r ∂μ≤∫ r,continuumAnnulusProfile (r:ℝ) ∂μ := by
    apply integral_mono hp hP
    intro r
    unfold p
    split
    · rename_i hr
      change 1 ≤ continuumAnnulusProfile (r:ℝ)
      rw [continuumAnnulusProfile_one _ hr.1 hr.2.le]
    · exact continuumAnnulusProfile_nonneg _
  exact (scalar_annulus_factor_pos k).trans_le hle

end MolecularGround
