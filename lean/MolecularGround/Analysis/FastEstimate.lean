module

public import MolecularGround.Analysis.FastCuts
public import MolecularGround.Analysis.FastAbsorption

/-!
# The weighted estimate for the continued function

The estimate of `IsRegionSolution.lintegral_weight_le` for the continued function in turned
coordinates, with the weight and the cutoffs of the fast electrons
(`IsFastContinuation.lintegral_fast_le`).
-/

open MeasureTheory Set Topology Metric
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {X₀ : Config n} {ρ L r₀ R₁ M q δ : ℝ} {η b : Config n → ℝ}
  {g : ℝ → ℝ}

/-- The configurations with a direction in a ball and a bounded distance. -/
def coneSet (j : Fin n) (q : ℝ) (X₀ : Config n) (δ r₀ R : ℝ) : Set (Config n) :=
  {x | r₀ ≤ ‖others j x‖ ∧ ‖others j x‖ ≤ R ∧ fastDirection j q x ∈ closedBall X₀ δ}

lemma isCompact_coneSet (hq : 0 < q) (h0 : 0 < r₀) (R : ℝ) :
    IsCompact (coneSet j q X₀ δ r₀ R) := by
  have h1 : coneSet j q X₀ δ r₀ R = (fun p : ℝ × Config n => rescale j p.1 (p.1 / q) p.2) ''
      (Icc r₀ R ×ˢ ({y | ‖others j y‖ = 1} ∩ closedBall X₀ δ)) := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hr := h0.trans_le h1
      exact ⟨(‖others j x‖, fastDirection j q x), ⟨⟨h1, h2⟩, norm_others_fastDirection hr, h3⟩,
        rescale_fastDirection hq hr⟩
    · rintro ⟨⟨r, y⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      have hr : 0 < r := h0.trans_le h1
      have h3' : ‖others j y‖ = 1 := h3
      have e1 : ‖others j (rescale j r (r / q) y)‖ = r := by
        rw [others_rescale, norm_smul, Real.norm_of_nonneg hr.le, h3', mul_one]
      have e2 : fastDirection j q (rescale j r (r / q) y) = y := by
        have e3 := fastDirection_rescale (j := j) hq (div_pos hr hq) y
        rwa [mul_div_cancel₀ _ hq.ne', h3', inv_one, one_smul] at e3
      exact ⟨by rwa [e1], by rwa [e1], by rwa [e2]⟩
  rw [h1]
  refine (isCompact_Icc.prod (isCompact_section δ)).image ?_
  have h2 : Continuous (block j : Config n → Config n) := by
    have h3 : (block j : Config n → Config n) = fun x => x - others j x :=
      funext fun x => eq_sub_of_add_eq' (others_add_block x)
    rw [h3]
    exact continuous_id.sub continuous_others
  have h3 : (fun p : ℝ × Config n => rescale j p.1 (p.1 / q) p.2) = fun p =>
      p.1 • others j p.2 + (p.1 / q) • block j p.2 := funext fun p => rescale_eq _ _ _
  rw [h3]
  exact (continuous_fst.smul (continuous_others.comp continuous_snd)).add
    ((continuous_fst.div_const q).smul (h2.comp continuous_snd))

section Cutoff

variable (hc : IsDirectionCut X₀ ρ L η b) (hg : IsRadialCut r₀ R₁ M g) (hq : 0 < q) (h0 : 0 < r₀)

include hc hg hq h0

lemma tsupport_fastCutoff_subset :
    tsupport (fastCutoff j q b g) ⊆ coneSet j q X₀ (3 * ρ) r₀ (2 * R₁) := by
  refine closure_minimal (fun x hx => ?_) (isCompact_coneSet hq h0 _).isClosed
  rw [Function.mem_support, fastCutoff] at hx
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hx
  exact ⟨le_of_not_gt fun h => h2 (hg.eq_zero_left _ h.le),
    le_of_not_gt fun h => h2 (hg.eq_zero_right _ h.le),
    ball_subset_closedBall (by_contra fun h => h1 (hc.right_eq_zero _ h))⟩

lemma isTest_fastCutoff : IsTest (fastCutoff j q b g) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, (isCompact_coneSet hq h0 _).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_fastCutoff_subset hc hg hq h0)⟩
  by_cases hx : 0 < ‖others j x‖
  · exact (contDiffAt_comp_fastDirection hx hc.smooth_right).mul
      (hg.smooth.contDiffAt.comp x (contDiffAt_norm_others hx))
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 x, ‖others j y‖ < r₀ :=
      (continuous_others (j := j)).norm.continuousAt.eventually_lt continuousAt_const
        ((not_lt.1 hx).trans_lt h0)
    filter_upwards [h1] with y hy
    rw [fastCutoff, hg.eq_zero_left _ hy.le, mul_zero]

end Cutoff

variable {mol : Molecule} {D c C : ℝ} {Ψ : Config n → ℂ} {u : ℝ → Config n → ℂ}

/-- The cone of directions lies in the region of the turned coordinates. -/
lemma coneSet_subset_turnedRegion (hP : IsPatch j c (conePatch j X₀ δ)) (hC : 1 ≤ C) {e : ℂ}
    (he : ‖e‖ = 1) (hϑ : 0 < e.re) (hq : 1 ≤ q) (h0 : q ^ 3 ≤ r₀)
    (hS : ∀ S ≥ q ^ 2, (q : ℂ) * e ∈ scaleSet C S) (R : ℝ) :
    coneSet j q X₀ δ r₀ R ⊆ turnedRegion j c C e := by
  rintro x ⟨h1, -, h3⟩
  have hq0 : 0 < q := by linarith
  have h2 : q ^ 3 ≤ ‖others j x‖ := h0.trans h1
  have hr : 0 < ‖others j x‖ := (by positivity : 0 < q ^ 3).trans_le h2
  set S := ‖others j x‖ / q with hSd
  have hS2 : q ^ 2 ≤ S := by
    rw [hSd, le_div_iff₀ hq0]
    linarith
  have hS0 : 0 < S := by positivity
  have e1 : q * S = ‖others j x‖ := mul_div_cancel₀ _ hq0.ne'
  obtain ⟨y, hy, hxy⟩ := mem_image_conePatch (j := j) hq0 hS0 e1.le (by rw [e1]; linarith) h3
  obtain ⟨s1, s2⟩ := hS S hS2
  have e2 : ((q : ℂ) * e).re = q * e.re := by simp
  have e3 : -((q : ℂ) * e).im / ((q : ℂ) * e).re = -e.im / e.re := by
    have : ((q : ℂ) * e).im = q * e.im := by simp
    rw [e2, this]
    field_simp
  rw [e2] at s1
  rw [e3, e2] at s2
  have hϑ1 : e.re ≤ 1 := re_le_one_of_unit he rfl
  rw [turnedRegion, mem_preimage, ← hxy, stretch_eq, rescale_rescale, one_mul]
  refine hP.rescale_mem hC ?_ ?_ ?_ hy
  · nlinarith
  · nlinarith
  · linarith

lemma one_add_log_sq_le {t : ℝ} (ht : 1 ≤ t) : (1 + Real.log t) ^ 2 ≤ 4 * t := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < √t := Real.sqrt_pos.2 h0
  have h2 : Real.log t = 2 * Real.log √t := by
    rw [Real.log_sqrt h0.le]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 := Real.log_nonneg ht
  have h5 : 1 + Real.log t ≤ 2 * √t := by linarith
  calc _ ≤ (2 * √t) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt h0.le]; ring

lemma fastSlope_mem (hη : ∀ y, η y ∈ Icc (0 : ℝ) 1) (T : ℝ) {x : Config n}
    (hr : 0 < ‖others j x‖) : η (fastDirection j q x) ^ 2 ≤ fastSlope j q T η x ∧
      fastSlope j q T η x ≤ 2 := by
  have h1 := hη (fastDirection j q x)
  have h2 : ‖others j x‖ ≤ √(T ^ 2 + ‖others j x‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg T])
  have h3 : ‖others j x‖ / √(T ^ 2 + ‖others j x‖ ^ 2) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
  have h4 : η (fastDirection j q x) ^ 2 ≤ 1 := pow_le_one₀ h1.1 h1.2
  constructor
  · rw [fastSlope]
    have : 0 ≤ ‖others j x‖ / √(T ^ 2 + ‖others j x‖ ^ 2) := by positivity
    linarith
  · rw [fastSlope]
    linarith

/-- The two distances in the cone of directions. -/
lemma coneSet_distances (hX : ‖pos X₀ j‖ = 1) (hδ : δ ≤ 1 / 20) (hq : 0 < q) (h0 : 0 < r₀) {R : ℝ}
    {x : Config n} (hx : x ∈ coneSet j q X₀ δ r₀ R) : 0 < ‖others j x‖ ∧ 0 < ‖pos x j‖ ∧
      ‖others j x‖ ≤ 2 * (q * ‖pos x j‖) ∧ q * ‖pos x j‖ ≤ 2 * ‖others j x‖ := by
  have hr := h0.trans_le hx.1
  have h1 := abs_le.1 (abs_norm_pos_sub_one_le hX hx.2.2)
  rw [norm_pos_fastDirection hq.le] at h1
  have h2 : 1 / 2 ≤ q * ‖pos x j‖ / ‖others j x‖ := by linarith
  have h3 : q * ‖pos x j‖ / ‖others j x‖ ≤ 2 := by linarith
  rw [le_div_iff₀ hr] at h2
  rw [div_le_iff₀ hr] at h3
  refine ⟨hr, ?_, by linarith, h3⟩
  by_contra h
  have : q * ‖pos x j‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (not_lt.1 h)
  linarith

/-- The angle is close to its limit in the cone of directions. -/
lemma norm_fastAngle_sub_le {e : ℂ} (he : ‖e‖ = 1) (hϑ : 0 < e.re) (hq : 0 < q) {x : Config n}
    (hr : 0 < ‖others j x‖) (hs : q * ‖pos x j‖ ≤ 2 * ‖others j x‖) :
    ‖fastAngle j e x - e‖ ≤ 4 / q ^ 2 := by
  refine (norm_complexRadius_sub_le hϑ _).trans ?_
  have h1 : ‖pos x j‖ / ‖others j x‖ ≤ 2 / q := by
    rw [div_le_div_iff₀ hr hq]
    linarith
  rw [he, div_one]
  calc _ ≤ (2 / q) ^ 2 := by gcongr
    _ = _ := by rw [div_pow]; norm_num

lemma sum_sq_partialDeriv_fastAngle_le {e : ℂ} (hϑ : 0 < e.re) {x : Config n}
    (hr : 0 < ‖others j x‖) (hs : 0 < ‖pos x j‖) (hsr : ‖pos x j‖ ≤ ‖others j x‖)
    (hP : 1 / 2 ≤ ‖fastAngle j e x‖) :
    ∑ p, ‖partialDeriv p (fastAngle j e) x‖ ^ 2 ≤ 8 * ‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4 := by
  have h1 := sum_field_sq (j := j) x (-(‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4)) (1 / ‖others j x‖ ^ 2)
  have h2 : ∀ p, ‖partialDeriv p (fastAngle j e) x‖ ^ 2 ≤
      4 * (-(‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4) * others j x p +
        1 / ‖others j x‖ ^ 2 * block j x p) ^ 2 := fun p => by
    rw [partialDeriv_fastAngle hϑ hr hs, norm_div, div_pow]
    have h3 : -((‖pos x j‖ : ℂ) ^ 2 / (‖others j x‖ : ℂ) ^ 4) * others j x p +
        1 / (‖others j x‖ : ℂ) ^ 2 * block j x p =
        ((-(‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4) * others j x p +
          1 / ‖others j x‖ ^ 2 * block j x p : ℝ) : ℂ) := by push_cast; rfl
    rw [h3, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_le_iff₀ (by positivity)]
    have h4 : (1 / 2 : ℝ) ^ 2 ≤ ‖fastAngle j e x‖ ^ 2 := by gcongr
    nlinarith [sq_nonneg (-(‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4) * others j x p +
        1 / ‖others j x‖ ^ 2 * block j x p)]
  refine (Finset.sum_le_sum fun p _ => h2 p).trans ?_
  rw [← Finset.mul_sum, h1]
  have h5 : (‖pos x j‖ / ‖others j x‖) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hr).2 hsr)
  calc _ = 4 * ‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4 * ((‖pos x j‖ / ‖others j x‖) ^ 2 + 1) := by
        field_simp
    _ ≤ 4 * ‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4 * (1 + 1) := by gcongr
    _ = _ := by ring

/-- The errors in one point of the cone of directions. -/
lemma fast_absorption {e : ℂ} (he : ‖e‖ = 1) (hϑ : 0 < e.re) (hc : IsDirectionCut X₀ ρ L η b)
    (hX : ‖pos X₀ j‖ = 1) (hδ : δ ≤ 1 / 20) {γ a K m T : ℝ} (hD : 0 < D) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (ha1 : a * (192 + 3072 * L ^ 2) ≤ D) (hq : 1 ≤ q) (hK : 1 ≤ K) (hm : 0 < m)
    (h1 : 48000 * γ ^ 2 ≤ D * m * K) (h2 : 240 * m ≤ D * K)
    (hq2 : 8 ≤ e.re * q ^ 2) (h3 : 1600 + 240 * C + 160 * γ * D ≤ D * m * (e.re ^ 2 * q))
    {R : ℝ} {x : Config n} (hx : x ∈ coneSet j q X₀ δ (K * q ^ 3) R) :
    60 * γ ^ 2 * e.re * ∑ p, partialDeriv p (fastLog j (K * q ^ 3)) x ^ 2 +
      6 * (∑ p, partialDeriv p (fastWeight j q (m * e.re * q) (a * e.re / q ^ 2) T (K * q ^ 3) η)
        x ^ 2) / e.re + 5 * (∑ p, ‖partialDeriv p (fastAngle j e) x‖ ^ 2) / e.re +
      3 * (C * (1 / (e.re * ‖others j x‖) + 1 / ‖pos x j‖ ^ 2)) +
      2 * γ * D * (1 / ‖pos x j‖) * (4 / q ^ 2) ≤
    D / 2 * ∑ p, x p / ‖others j x‖ *
      partialDeriv p (fastWeight j q (m * e.re * q) (a * e.re / q ^ 2) T (K * q ^ 3) η) x := by
  have hq0 : 0 < q := by linarith
  have hr₀ : 0 < K * q ^ 3 := by positivity
  obtain ⟨hr, hs, hs1, hs2⟩ := coneSet_distances hX hδ hq0 hr₀ hx
  have hϑ1 : e.re ≤ 1 := re_le_one_of_unit he rfl
  have hq3 : 2 ≤ q := by nlinarith
  have hl : 1 ≤ ‖others j x‖ / (K * q ^ 3) := (one_le_div hr₀).2 hx.1
  obtain ⟨g1, g2⟩ := fastSlope_mem (q := q) hc.left_mem T hr
  have hP : 1 / 2 ≤ ‖fastAngle j e x‖ := by
    refine half_le_norm_near_unit he rfl (norm_fastAngle_sub_le he hϑ hq0 hr hs2) ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  rw [sum_mul_partialDeriv_fastWeight hr hr₀ hc.smooth_left]
  refine fast_errors_le (L := L) (l := Real.log (‖others j x‖ / (K * q ^ 3)))
    (η := η (fastDirection j q x)) hD hγ hC ha ha1 hϑ hϑ1 hq hK hm h1 h2 h3 hx.1 hs1 hs2
    (Real.log_nonneg hl) ?_ g1 g2 ?_ ?_ ?_
  · have := one_add_log_sq_le hl
    calc _ ≤ 4 * (‖others j x‖ / (K * q ^ 3)) * (K * q ^ 3) := by gcongr
      _ = _ := by field_simp
  · rw [Finset.sum_congr rfl fun p _ => by rw [partialDeriv_fastLog hr hs hr₀], sum_field_sq]
    refine le_of_eq ?_
    field_simp
  · exact sum_sq_partialDeriv_fastWeight_le hr hr₀ hc.smooth_left hq hs2 (hc.left_le _)
  · refine sum_sq_partialDeriv_fastAngle_le hϑ hr hs ?_ hP
    nlinarith

/-- The continued function in turned coordinates, divided by the leading exponential. -/
def turnedWave (j : Fin n) (D γ : ℝ) (e : ℂ) (u : ℝ → Config n → ℂ) (r₀ : ℝ) (x : Config n) : ℂ :=
  Complex.exp (D * fastRadius j e x - γ * e * fastLog j r₀ x) * atScale j u e x

lemma turnedRegion_distances (hC : 1 ≤ C) {e : ℂ} (hϑ : 0 < e.re) {x : Config n}
    (hx : x ∈ turnedRegion j c C e) : 0 < ‖others j x‖ ∧ 0 < ‖pos x j‖ := by
  rw [turnedRegion, mem_preimage, stretch_eq] at hx
  obtain ⟨h1, h2, -⟩ := hx
  rw [pos_rescale_self, one_smul] at h1 h2
  rw [others_rescale, norm_smul, Real.norm_of_nonneg hϑ.le] at h2
  have h3 : 0 < ‖pos x j‖ := by linarith
  exact ⟨pos_of_mul_pos_right ((by positivity : 0 < C * ‖pos x j‖).trans h2) hϑ.le, h3⟩

section Sums

variable {e : ℂ} {x : Config n} (hr : 0 < ‖others j x‖) (hs : 0 < ‖pos x j‖)

include hr hs

lemma turnCoeff_mul_partialDeriv (he : ‖e‖ = 1) (hϑ : 0 < e.re) (p : Fin n × Fin 3) :
    turnCoeff j e p * fastAngle j e x * partialDeriv p (fastRadius j e) x =
      ((x p / ‖others j x‖ : ℝ) : ℂ) := by
  have h1 := fastAngle_ne_zero (j := j) (x := x) hϑ
  have h2 : (‖others j x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 := mul_conj_eq_one he
  rw [partialDeriv_fastRadius hϑ hr hs, turnCoeff, others_apply, block_apply]
  push_cast
  split_ifs
  · field_simp
    simp
  · field_simp
    push_cast
    linear_combination (x p : ℂ) * (e * (starRingEnd ℂ) e + 1) * h3

lemma sum_mul_partialDeriv_fastRadius (hϑ : 0 < e.re) :
    ∑ p, ((x p / ‖others j x‖ : ℝ) : ℂ) * partialDeriv p (fastRadius j e) x =
      fastAngle j e x := by
  have h1 := fastAngle_ne_zero (j := j) (x := x) hϑ
  have h2 : (‖others j x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 := sum_mul_field_complex (j := j) x (e ^ 2) 1
  have h4 := fastAngle_sq (j := j) (x := x) hϑ
  have h5 : ∀ p, ((x p / ‖others j x‖ : ℝ) : ℂ) * partialDeriv p (fastRadius j e) x =
      (fastAngle j e x * (‖others j x‖ : ℂ) ^ 2)⁻¹ *
        ((x p : ℂ) * (e ^ 2 * others j x p + 1 * block j x p)) := fun p => by
    rw [partialDeriv_fastRadius hϑ hr hs]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun p _ => h5 p, ← Finset.mul_sum, h3, inv_mul_eq_div,
    div_eq_iff (by positivity)]
  field_simp at h4
  linear_combination -h4

lemma sum_mul_partialDeriv_fastAngle (hϑ : 0 < e.re) :
    ∑ p, partialDeriv p (fastAngle j e) x * ((x p / ‖others j x‖ : ℝ) : ℂ) = 0 := by
  have h2 : (‖others j x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 := sum_mul_field_complex (j := j) x
    (-((‖pos x j‖ : ℂ) ^ 2 / (‖others j x‖ : ℂ) ^ 4)) (1 / (‖others j x‖ : ℂ) ^ 2)
  have h5 : ∀ p, partialDeriv p (fastAngle j e) x * ((x p / ‖others j x‖ : ℝ) : ℂ) =
      (fastAngle j e x * (‖others j x‖ : ℂ))⁻¹ * ((x p : ℂ) *
        (-((‖pos x j‖ : ℂ) ^ 2 / (‖others j x‖ : ℂ) ^ 4) * others j x p +
          1 / (‖others j x‖ : ℂ) ^ 2 * block j x p)) := fun p => by
    rw [partialDeriv_fastAngle hϑ hr hs, mul_inv]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun p _ => h5 p, ← Finset.mul_sum, h3]
  field_simp
  ring

lemma sum_mul_partialDeriv_fastLog (h0 : 0 < r₀) :
    ∑ p, x p / ‖others j x‖ * partialDeriv p (fastLog j r₀) x = 1 / ‖pos x j‖ := by
  have h3 := sum_mul_field (j := j) x
    ((1 + Real.log (‖others j x‖ / r₀)) / (‖pos x j‖ * ‖others j x‖))
    (-(‖others j x‖ * Real.log (‖others j x‖ / r₀) / ‖pos x j‖ ^ 3))
  have h5 : ∀ p, x p / ‖others j x‖ * partialDeriv p (fastLog j r₀) x = ‖others j x‖⁻¹ * (x p *
      ((1 + Real.log (‖others j x‖ / r₀)) / (‖pos x j‖ * ‖others j x‖) * others j x p +
        -(‖others j x‖ * Real.log (‖others j x‖ / r₀) / ‖pos x j‖ ^ 3) * block j x p)) :=
    fun p => by
      rw [partialDeriv_fastLog hr hs h0]
      ring
  rw [Finset.sum_congr rfl fun p _ => h5 p, ← Finset.mul_sum, h3]
  field_simp
  ring

end Sums

/-- **The weighted estimate for the continued function.** The left side has the gain from the
weight, and the right side contains only derivatives of the cutoff. -/
theorem IsFastContinuation.lintegral_fast_le (h : IsFastContinuation mol D j c C Ψ u)
    (hC : 1 ≤ C) (hD : 0 < D) {e : ℂ} (he : ‖e‖ = 1) (hϑ : 0 < e.re)
    (hP : IsPatch j c (conePatch j X₀ (3 * ρ))) (hc : IsDirectionCut X₀ ρ L η b)
    (hX : ‖pos X₀ j‖ = 1) (hδ : 3 * ρ ≤ 1 / 20) {a K m T : ℝ} (hZ : 0 ≤ mol.totalCharge)
    (ha : 0 ≤ a) (ha1 : a * (192 + 3072 * L ^ 2) ≤ D) (hq : 1 ≤ q) (hK : 1 ≤ K) (hm : 0 < m)
    (h1 : 48000 * (mol.totalCharge / D) ^ 2 ≤ D * m * K) (h2 : 240 * m ≤ D * K)
    (hq2 : 8 ≤ e.re * q ^ 2)
    (h3 : 1600 + 240 * C + 160 * (mol.totalCharge / D) * D ≤ D * m * (e.re ^ 2 * q))
    (hS : ∀ S ≥ q ^ 2, (q : ℂ) * e ∈ scaleSet C S) (hg : IsRadialCut (K * q ^ 3) R₁ M g) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-fastWeight j q (m * e.re * q) (a * e.re / q ^ 2) T
        (K * q ^ 3) η x) * ‖turnedWave j D (mol.totalCharge / D) e u (K * q ^ 3) x‖ ^ 2 *
        (fastCutoff j q b g x ^ 2 * (D / 2 * (m * e.re * q / ‖others j x‖)))) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-fastWeight j q (m * e.re * q) (a * e.re / q ^ 2) T
        (K * q ^ 3) η x) * ‖turnedWave j D (mol.totalCharge / D) e u (K * q ^ 3) x‖ ^ 2 *
        (21 * (∑ p, partialDeriv p (fastCutoff j q b g) x ^ 2) / e.re +
          2 * D * fastCutoff j q b g x *
            |∑ p, x p / ‖others j x‖ * partialDeriv p (fastCutoff j q b g) x|)) := by
  obtain ⟨U, G, hG, hU⟩ := h.exists_isRegionSolution hC hD.le he hϑ
  have hq0 : 0 < q := by linarith
  have hr₀ : 0 < K * q ^ 3 := by positivity
  have hq3 : q ^ 3 ≤ K * q ^ 3 := le_mul_of_one_le_left (by positivity) hK
  set γ := mol.totalCharge / D with hγd
  have hγ : 0 ≤ γ := by positivity
  have hs := tsupport_fastCutoff_subset (j := j) hc hg hq0 hr₀
  have hsub := coneSet_subset_turnedRegion hP hC he hϑ hq hq3 hS (2 * R₁)
  have hreg := fun x (hx : x ∈ turnedRegion j c C e) => turnedRegion_distances hC hϑ hx
  have hdist := fun x (hx : x ∈ tsupport (fastCutoff j q b g)) =>
    coneSet_distances hX hδ hq0 hr₀ (hs hx)
  have hγD : ∀ s : ℝ, γ * D * (1 / s) = mol.totalCharge / s := fun s => by
    rw [hγd, div_mul_cancel₀ _ hD.ne', mul_one_div]
  refine le_trans ?_ (hG.lintegral_weight_le (R := fastRadius j e) (P := fastAngle j e)
    (f := fastLog j (K * q ^ 3))
    (lam := fastWeight j q (m * e.re * q) (a * e.re / q ^ 2) T (K * q ^ 3) η)
    (χ := fastCutoff j q b g) (A := fun p x => x p / ‖others j x‖) (ν := fun x => 1 / ‖pos x j‖)
    (ε := fun x => C * (1 / (e.re * ‖others j x‖) + 1 / ‖pos x j‖ ^ 2)) (δ := 4 / q ^ 2)
    (isOpen_turnedRegion e) he rfl hϑ ?_ hγ hD.le (isTurnCoeff_turnCoeff e)
    (fun x hx => (contDiffAt_fastRadius hϑ (hreg x hx).1 (hreg x hx).2).contDiffWithinAt)
    (fun x hx => (contDiffAt_fastAngle hϑ (hreg x hx).1 (hreg x hx).2).contDiffWithinAt)
    (fun x hx => (contDiffAt_fastLog (hreg x hx).1 (hreg x hx).2 hr₀).contDiffWithinAt)
    (fun x hx => (contDiffAt_fastWeight (hreg x hx).1 hr₀ hc.smooth_left).contDiffWithinAt)
    (isTest_fastCutoff hc hg hq0 hr₀) (hs.trans hsub)
    (fun x => mul_nonneg (hc.right_mem _).1 (hg.mem _).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    change _ ≤ Real.exp (-_) * ‖turnedWave j D γ e u (K * q ^ 3) x‖ ^ 2 * _
    by_cases hx : x ∈ tsupport (fastCutoff j q b g)
    · obtain ⟨hr, -⟩ := hdist x hx
      rw [sum_mul_partialDeriv_fastWeight hr hr₀ hc.smooth_left]
      gcongr
      have := (sq_nonneg _).trans (fastSlope_mem (q := q) hc.left_mem T hr).1
      have : 0 ≤ 2 * (a * e.re / q ^ 2) * fastSlope j q T η x := by positivity
      linarith
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  · exact fun x hx => norm_fastAngle_sub_le he hϑ hq0 (hdist x hx).1 (hdist x hx).2.2.2
  · exact fun x hx => turnCoeff_mul_partialDeriv (hdist x hx).1 (hdist x hx).2.1 he hϑ
  · exact fun x hx => sum_mul_partialDeriv_fastRadius (hdist x hx).1 (hdist x hx).2.1 hϑ
  · exact fun x hx => sum_mul_partialDeriv_fastLog (hdist x hx).1 (hdist x hx).2.1 hr₀
  · exact fun x hx => by positivity
  · exact fun x hx => sum_mul_partialDeriv_fastAngle (hdist x hx).1 (hdist x hx).2.1 hϑ
  · intro x hx
    rw [hγD]
    exact hU x (hsub (hs hx))
  · exact fun x hx => fast_absorption he hϑ hc hX hδ hD hγ (by linarith) ha ha1 hq hK hm h1 h2 hq2
      h3 (hs hx)

end MolecularGround
