module

public import MolecularGround.Analysis.CurveFamily
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The profile of the curve

There are slopes `σ` for every size `Y` that are `σ(s) = s` for `4Y ≤ |s| ≤ LY`, where the integral
`∫₀ˢ σ` is exactly `s² / 2` (`exists_isSlope`). For `s > 0` the integral of `σ` is the mean value
over `a` between `3Y` and `4Y` of the convex functions that are zero up to `a/2`, linear with the
slope `a` up to `a`, and `s² / 2` from `a` on.
-/

open MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

@[expose] public noncomputable section

namespace MolecularGround

/-- A smooth weight on the interval from `3` to `4` with the integral one. -/
structure IsSlopeWeight (ν : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ν
  nonneg : ∀ a, 0 ≤ ν a
  zero : ∀ a, a ≤ 3 ∨ 4 ≤ a → ν a = 0
  integral : ∫ a in (0 : ℝ)..4, ν a = 1

lemma exists_isSlopeWeight : ∃ ν, IsSlopeWeight ν := by
  let f : ContDiffBump (7 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have h0 : ∀ a, a ≤ 3 ∨ 4 ≤ a → f.normed volume a = 0 := fun a ha => by
    refine Function.notMem_support.1 fun h => ?_
    rw [f.support_normed_eq, Real.ball_eq_Ioo] at h
    change a ∈ Ioo (7 / 2 - 1 / 2 : ℝ) (7 / 2 + 1 / 2) at h
    norm_num at h
    grind
  refine ⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, h0, ?_⟩
  rw [integral_of_le (by norm_num), setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
    h0 a ?_, f.integral_normed]
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at ha
  rcases ha with h | h
  exacts [.inl (by linarith), .inr h.le]

namespace IsSlopeWeight

variable {ν : ℝ → ℝ} (h : IsSlopeWeight ν)

/-- The moments of the weight up to `s`. -/
def moment (ν : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ := ∫ a in (0 : ℝ)..s, a ^ k * ν a

/-- The part of the slope for `s > 0`. -/
def half (ν : ℝ → ℝ) (s : ℝ) : ℝ := moment ν 1 (2 * s) - moment ν 1 s + s * moment ν 0 s

/-- The derivative of `half`. -/
def halfDeriv (ν : ℝ → ℝ) (s : ℝ) : ℝ := 4 * s * ν (2 * s) + moment ν 0 s

/-- The integral of `half`. -/
def halfArea (ν : ℝ → ℝ) (s : ℝ) : ℝ := s * (moment ν 1 (2 * s) - moment ν 1 s) -
  (moment ν 2 (2 * s) - moment ν 2 s) / 2 + s ^ 2 * moment ν 0 s / 2

include h

lemma continuous_mul (k : ℕ) : Continuous fun a => a ^ k * ν a :=
  (continuous_id.pow k).mul h.smooth.continuous

lemma hasDerivAt_moment (k : ℕ) (s : ℝ) : HasDerivAt (moment ν k) (s ^ k * ν s) s :=
  integral_hasDerivAt_right ((h.continuous_mul k).intervalIntegrable _ _)
    ((h.continuous_mul k).stronglyMeasurableAtFilter _ _) (h.continuous_mul k).continuousAt

lemma hasDerivAt_moment_two_mul (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s => moment ν k (2 * s)) (2 * ((2 * s) ^ k * ν (2 * s))) s := by
  have h1 := (h.hasDerivAt_moment k (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
  exact h1.congr_deriv (by ring)

lemma hasDerivAt_half (s : ℝ) : HasDerivAt (half ν) (halfDeriv ν s) s := by
  have h1 := ((h.hasDerivAt_moment_two_mul 1 s).sub (h.hasDerivAt_moment 1 s)).add
    ((hasDerivAt_id s).mul (h.hasDerivAt_moment 0 s))
  refine h1.congr_deriv ?_
  simp only [halfDeriv, id]
  ring

lemma hasDerivAt_halfArea (s : ℝ) : HasDerivAt (halfArea ν) (half ν s) s := by
  have h1 := (((hasDerivAt_id s).mul ((h.hasDerivAt_moment_two_mul 1 s).sub
    (h.hasDerivAt_moment 1 s))).sub (((h.hasDerivAt_moment_two_mul 2 s).sub
      (h.hasDerivAt_moment 2 s)).div_const 2)).add
        ((((hasDerivAt_id s).pow 2).mul (h.hasDerivAt_moment 0 s)).div_const 2)
  refine h1.congr_deriv ?_
  simp only [half, id, Pi.sub_apply, Pi.pow_apply]
  ring

lemma moment_eq_zero (k : ℕ) {s : ℝ} (hs : s ≤ 3) : moment ν k s = 0 := by
  refine (integral_congr (g := fun _ => 0) fun a ha => ?_).trans (by simp)
  have h1 : a ≤ 3 := (mem_uIcc.1 ha).elim (fun h => h.2.trans hs) fun h => by linarith [h.2]
  simp [h.zero a (.inl h1)]

lemma moment_eq (k : ℕ) {s : ℝ} (hs : 4 ≤ s) : moment ν k s = moment ν k 4 := by
  rw [moment, moment, ← integral_add_adjacent_intervals (b := 4)
    ((h.continuous_mul k).intervalIntegrable _ _) ((h.continuous_mul k).intervalIntegrable _ _),
    add_eq_left]
  refine (integral_congr (g := fun _ => 0) fun a ha => ?_).trans (by simp)
  rw [uIcc_of_le hs] at ha
  simp [h.zero a (.inr ha.1)]

lemma moment_zero_mono : Monotone (moment ν 0) :=
  monotone_of_deriv_nonneg (fun s => (h.hasDerivAt_moment 0 s).differentiableAt) fun s => by
    rw [(h.hasDerivAt_moment 0 s).deriv, pow_zero, one_mul]
    exact h.nonneg s

lemma moment_zero_four : moment ν 0 4 = 1 := by simpa [moment] using h.integral

lemma moment_zero_nonneg (s : ℝ) : 0 ≤ moment ν 0 s := by
  rcases le_total s 3 with h1 | h1
  · rw [h.moment_eq_zero 0 h1]
  · rw [← h.moment_eq_zero 0 le_rfl]
    exact h.moment_zero_mono h1

lemma moment_zero_le (s : ℝ) : moment ν 0 s ≤ 1 := by
  rcases le_total s 4 with h1 | h1
  · rw [← h.moment_zero_four]
    exact h.moment_zero_mono h1
  · rw [h.moment_eq 0 h1, h.moment_zero_four]

lemma halfDeriv_nonneg (s : ℝ) : 0 ≤ halfDeriv ν s := by
  refine add_nonneg ?_ (h.moment_zero_nonneg s)
  rcases le_total s 0 with h1 | h1
  · rw [h.zero _ (.inl (by linarith)), mul_zero]
  · exact mul_nonneg (by linarith) (h.nonneg _)

lemma half_eq_zero {s : ℝ} (hs : s ≤ 3 / 2) :
    halfDeriv ν s = 0 ∧ half ν s = 0 ∧ halfArea ν s = 0 := by
  have h1 := fun k => h.moment_eq_zero k (show 2 * s ≤ 3 by linarith)
  have h2 := fun k => h.moment_eq_zero k (show s ≤ 3 by linarith)
  simp [halfDeriv, half, halfArea, h1, h2, h.zero (2 * s) (.inl (by linarith))]

lemma half_eq {s : ℝ} (hs : 4 ≤ s) : half ν s = s ∧ halfArea ν s = s ^ 2 / 2 := by
  have h1 := fun k => h.moment_eq k (show 4 ≤ 2 * s by linarith)
  have h2 := fun k => h.moment_eq k hs
  simp [half, halfArea, h1, h2, h.moment_zero_four]

/-- The mean value of the squares `(s - a)² / 2` is not negative. -/
lemma halfArea_le {s : ℝ} (hs : 0 ≤ s) : halfArea ν s ≤ s ^ 2 / 2 := by
  have i1 := fun k => (h.continuous_mul k).intervalIntegrable (μ := volume)
  have h1 : ∀ k, moment ν k (2 * s) - moment ν k s = ∫ a in s..(2 * s), a ^ k * ν a := fun k =>
    integral_interval_sub_left (i1 k _ _) (i1 k _ _)
  have h2 : 0 ≤ ∫ a in s..(2 * s), (s - a) ^ 2 * ν a :=
    integral_nonneg (by linarith) fun a _ => mul_nonneg (sq_nonneg _) (h.nonneg a)
  have h3 : ∫ a in s..(2 * s), (s - a) ^ 2 * ν a =
      s ^ 2 * (moment ν 0 (2 * s) - moment ν 0 s) -
        2 * s * (moment ν 1 (2 * s) - moment ν 1 s) + (moment ν 2 (2 * s) - moment ν 2 s) := by
    rw [h1, h1, h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((i1 0 _ _).const_mul _) ((i1 1 _ _).const_mul _),
      ← intervalIntegral.integral_add (((i1 0 _ _).const_mul _).sub ((i1 1 _ _).const_mul _))
        (i1 2 _ _)]
    refine integral_congr fun a _ => ?_
    ring
  have h4 : s ^ 2 * moment ν 0 (2 * s) ≤ s ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (h.moment_zero_le _) (sq_nonneg s)
  rw [halfArea]
  linarith

lemma contDiff_halfDeriv : ContDiff ℝ ∞ (halfDeriv ν) := by
  have h1 : ContDiff ℝ ∞ (moment ν 0) := by
    refine contDiff_infty_iff_deriv.2 ⟨fun s => (h.hasDerivAt_moment 0 s).differentiableAt, ?_⟩
    have h2 : deriv (moment ν 0) = ν := funext fun s => by
      simpa using (h.hasDerivAt_moment 0 s).deriv
    rw [h2]
    exact h.smooth
  exact ((contDiff_const.mul contDiff_id).mul
    (h.smooth.comp (contDiff_const.mul contDiff_id))).add h1

end IsSlopeWeight

/-- The profile of size one. Its derivative is the even function `w`. -/
lemma exists_profile (L : ℝ) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
    (∀ r, 0 ≤ w r) ∧ (∀ r, |r| ≤ 1 → w r = 0) ∧
    (∀ s, 2 * ∫ r in (0 : ℝ)..s, ∫ q in (0 : ℝ)..r, w q ≤ s ^ 2) ∧
    ∀ s, 4 ≤ |s| → |s| ≤ L → ∫ q in (0 : ℝ)..s, w q = s ∧
      2 * ∫ r in (0 : ℝ)..s, ∫ q in (0 : ℝ)..r, w q = s ^ 2 := by
  obtain ⟨ν, h⟩ := exists_isSlopeWeight
  let χ : ContDiffBump (0 : ℝ) := ⟨|L| + 1, |L| + 2, by positivity, by linarith⟩
  let v : ℝ → ℝ := fun r => IsSlopeWeight.halfDeriv ν r + IsSlopeWeight.halfDeriv ν (-r)
  let w : ℝ → ℝ := fun r => χ r * χ (-r) * v r
  have hv : ContDiff ℝ ∞ v := h.contDiff_halfDeriv.add (h.contDiff_halfDeriv.comp contDiff_neg)
  have hv0 : ∀ r, 0 ≤ v r := fun r => add_nonneg (h.halfDeriv_nonneg _) (h.halfDeriv_nonneg _)
  have hw : ContDiff ℝ ∞ w := (χ.contDiff.mul (χ.contDiff.comp contDiff_neg)).mul hv
  have hχ1 : ∀ r, |r| ≤ L → w r = v r := fun r hr => by
    have h1 : ∀ r, |r| ≤ L → χ r = 1 := fun r hr => χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      change |r| ≤ |L| + 1
      linarith [le_abs_self L])
    simp only [w, h1 r hr, h1 (-r) (by rwa [abs_neg]), one_mul]
  have hwv : ∀ r, w r ≤ v r := fun r =>
    mul_le_of_le_one_left (hv0 r) ((mul_le_of_le_one_left χ.nonneg χ.le_one).trans χ.le_one)
  have hw0 : ∀ r, 0 ≤ w r := fun r => mul_nonneg (mul_nonneg χ.nonneg χ.nonneg) (hv0 r)
  have heven : ∀ r, w (-r) = w r := fun r => by
    simp only [w, v, neg_neg]
    ring
  let σ : ℝ → ℝ := fun s => ∫ q in (0 : ℝ)..s, w q
  let σ' : ℝ → ℝ := fun s => IsSlopeWeight.half ν s - IsSlopeWeight.half ν (-s)
  let g : ℝ → ℝ := fun s => IsSlopeWeight.halfArea ν s + IsSlopeWeight.halfArea ν (-s)
  have iw := fun a b => hw.continuous.intervalIntegrable (μ := volume) a b
  have iv := fun a b => hv.continuous.intervalIntegrable (μ := volume) a b
  have hσc : Continuous σ := continuous_primitive iw 0
  have d1 : ∀ s, HasDerivAt σ' (v s) s := fun s => by
    refine ((h.hasDerivAt_half s).sub ((h.hasDerivAt_half (-s)).comp s
      (hasDerivAt_neg s))).congr_deriv ?_
    simp only [v]
    ring
  have hσ'c : Continuous σ' := continuous_iff_continuousAt.2 fun s => (d1 s).continuousAt
  have d2 : ∀ s, HasDerivAt g (σ' s) s := fun s => by
    refine ((h.hasDerivAt_halfArea s).add ((h.hasDerivAt_halfArea (-s)).comp s
      (hasDerivAt_neg s))).congr_deriv ?_
    simp only [σ']
    ring
  have e1 : ∀ s, ∫ q in (0 : ℝ)..s, v q = σ' s := fun s => by
    rw [integral_eq_sub_of_hasDerivAt (fun q _ => d1 q) (iv _ _)]
    simp [σ']
  have e2 : ∀ s, ∫ q in (0 : ℝ)..s, σ' q = g s := fun s => by
    rw [integral_eq_sub_of_hasDerivAt (fun q _ => d2 q) (hσ'c.intervalIntegrable _ _)]
    simp [g, (h.half_eq_zero (s := 0) (by norm_num)).2.2]
  have e3 : ∀ s, σ (-s) = -σ s := fun s => by
    have h1 := integral_comp_neg (a := 0) (b := s) w
    simp only [heven, neg_zero] at h1
    simp only [σ]
    rw [h1, integral_symm]
  have e4 : ∀ s, ∫ r in (0 : ℝ)..(-s), σ r = ∫ r in (0 : ℝ)..s, σ r := fun s => by
    have h1 := integral_comp_neg (a := 0) (b := s) σ
    simp only [e3, neg_zero, intervalIntegral.integral_neg] at h1
    rw [integral_symm, ← h1, neg_neg]
  have h5 : ∀ s, 0 ≤ s → σ s ≤ σ' s := fun s hs => by
    rw [← e1]
    exact integral_mono_on hs (iw _ _) (iv _ _) fun q _ => hwv q
  have h6 : ∀ s, 0 ≤ s → g s = IsSlopeWeight.halfArea ν s := fun s hs => by
    simp [g, (h.half_eq_zero (s := -s) (by linarith)).2.2]
  have h7 : ∀ s, 0 ≤ s → 2 * ∫ r in (0 : ℝ)..s, σ r ≤ s ^ 2 := fun s hs => by
    have h8 : ∫ r in (0 : ℝ)..s, σ r ≤ g s := by
      rw [← e2]
      exact integral_mono_on hs (hσc.intervalIntegrable _ _) (hσ'c.intervalIntegrable _ _)
        fun q hq => h5 q hq.1
    linarith [h6 s hs, h.halfArea_le hs]
  have h8 : ∀ s, 4 ≤ s → s ≤ L → σ s = s ∧ 2 * ∫ r in (0 : ℝ)..s, σ r = s ^ 2 := by
    intro s hs hsL
    have h9 : ∀ r ∈ uIcc 0 s, σ r = σ' r := fun r hr => by
      rw [uIcc_of_le (by linarith)] at hr
      rw [← e1]
      refine integral_congr fun q hq => hχ1 q ?_
      rw [uIcc_of_le hr.1] at hq
      rw [abs_of_nonneg hq.1]
      linarith [hq.2, hr.2]
    refine ⟨?_, ?_⟩
    · rw [h9 s right_mem_uIcc]
      simp only [σ', (h.half_eq hs).1, (h.half_eq_zero (s := -s) (by linarith)).2.1, sub_zero]
    · rw [integral_congr h9, e2, h6 s (by linarith), (h.half_eq hs).2]
      ring
  refine ⟨w, hw, ?_, hw0, fun r hr => ?_, fun s => ?_, fun s hs hsL => ?_⟩
  · exact (χ.hasCompactSupport.mul_right).mul_right
  · have h1 := abs_le.1 hr
    simp only [w, v, (h.half_eq_zero (s := r) (by linarith)).1,
      (h.half_eq_zero (s := -r) (by linarith)).1, add_zero, mul_zero]
  · rcases le_total 0 s with hs | hs
    · exact h7 s hs
    · have h1 := h7 (-s) (by linarith)
      rwa [e4, neg_sq] at h1
  · rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at hs hsL
      exact h8 s hs hsL
    · rw [abs_of_nonpos hs0] at hs hsL
      obtain ⟨h1, h2⟩ := h8 (-s) hs hsL
      rw [e3] at h1
      rw [e4, neg_sq] at h2
      exact ⟨neg_inj.1 h1, h2⟩

/-- **Slopes of every size.** -/
theorem exists_isSlope (L : ℝ) : ∃ C ≥ 1, ∀ Y > 0, ∃ σ, IsSlope C Y σ ∧
    ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → σ s = s ∧ 2 * ∫ r in (0 : ℝ)..s, σ r = s ^ 2 := by
  obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ := exists_profile L
  obtain ⟨M, hM⟩ := h2.exists_bound_of_continuous h1.continuous
  obtain ⟨M', hM'⟩ := h2.deriv.exists_bound_of_continuous (h1.continuous_deriv (by simp))
  let σ : ℝ → ℝ := fun s => ∫ q in (0 : ℝ)..s, w q
  have d1 : ∀ s, HasDerivAt σ (w s) s := fun s =>
    integral_hasDerivAt_right (h1.continuous.intervalIntegrable _ _)
      (h1.continuous.stronglyMeasurableAtFilter _ _) h1.continuous.continuousAt
  have hσ : ContDiff ℝ ∞ σ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun s => (d1 s).differentiableAt, ?_⟩
    rwa [show deriv σ = w from funext fun s => (d1 s).deriv]
  refine ⟨max 1 (max M M'), le_max_left _ _, fun Y hY => ?_⟩
  have d2 : ∀ s, HasDerivAt (fun s => Y * σ (s / Y)) (w (s / Y)) s := fun s => by
    refine (((d1 (s / Y)).comp s ((hasDerivAt_id s).div_const Y)).const_mul Y).congr_deriv ?_
    field_simp
  have e2 : deriv (fun s => Y * σ (s / Y)) = fun s => w (s / Y) := funext fun s => (d2 s).deriv
  have d3 : ∀ s, HasDerivAt (fun s => w (s / Y)) (deriv w (s / Y) / Y) s := fun s => by
    refine ((h1.differentiable (by simp) (s / Y)).hasDerivAt.comp s
      ((hasDerivAt_id s).div_const Y)).congr_deriv ?_
    field_simp
  have e3 : ∀ s, 2 * ∫ r in (0 : ℝ)..s, Y * σ (r / Y) =
      Y ^ 2 * (2 * ∫ r in (0 : ℝ)..(s / Y), σ r) := fun s => by
    rw [intervalIntegral.integral_const_mul, integral_comp_div _ hY.ne', zero_div, smul_eq_mul]
    ring
  refine ⟨fun s => Y * σ (s / Y), ⟨?_, fun s hs => ?_, fun s => ?_, fun s => ?_, fun s => ?_, ?_,
    fun s => ?_⟩, fun s hs hsL => ?_⟩
  · exact contDiff_const.mul (hσ.comp (contDiff_id.div_const Y))
  · have h7 : σ (s / Y) = 0 := by
      refine (integral_congr (g := fun _ => 0) fun q hq => h4 q ?_).trans (by simp)
      have h8 : |q| ≤ |s / Y| := by
        rcases mem_uIcc.1 hq with h | h
        · rw [abs_of_nonneg h.1]
          exact h.2.trans (le_abs_self _)
        · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]
          linarith [h.1]
      refine h8.trans ?_
      rw [abs_div, abs_of_pos hY]
      exact (div_le_one hY).2 hs
    simp [h7]
  · rw [e2]
    exact h3 _
  · rw [e2]
    exact ((le_abs_self _).trans (hM _)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [e2, (d3 s).deriv, abs_div, abs_of_pos hY]
    gcongr
    exact (hM' _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine ⟨Y * ∫ q, ‖w q‖, fun s => ?_⟩
    rw [abs_mul, abs_of_pos hY]
    refine mul_le_mul_of_nonneg_left ?_ hY.le
    refine (norm_integral_le_integral_norm_uIoc (f := w)).trans ?_
    exact setIntegral_le_integral (h1.continuous.integrable_of_hasCompactSupport h2).norm
      (.of_forall fun _ => norm_nonneg _)
  · rw [e3]
    calc _ ≤ Y ^ 2 * (s / Y) ^ 2 := mul_le_mul_of_nonneg_left (h5 _) (sq_nonneg Y)
      _ = s ^ 2 := by field_simp
  · have h7 : |s / Y| = |s| / Y := by rw [abs_div, abs_of_pos hY]
    obtain ⟨h8, h9⟩ := h6 (s / Y) (by rwa [h7, le_div_iff₀ hY]) (by rwa [h7, div_le_iff₀ hY])
    refine ⟨?_, ?_⟩
    · change Y * ∫ q in (0 : ℝ)..(s / Y), w q = s
      rw [h8]
      field_simp
    · rw [e3, h9]
      field_simp

end MolecularGround
