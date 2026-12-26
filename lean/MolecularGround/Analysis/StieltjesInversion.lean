module

public import Mathlib

/-!
# Stieltjes inversion

Let `Φ z = ∑ i, c i * ∫ (s - z)⁻¹ dμ i(s)` with finite measures `μ i` on the real line and complex
numbers `c i`. If the jump `Φ (x + iε) - Φ (x - iε)` tends to zero for `ε ↓ 0`, locally uniformly in
`x > 0`, then `∑ i, c i * μ i (0, ∞) = 0`.

The integral of the jump over `a ≤ x ≤ b` is an integral of
`2 (arctan ((b - s) / ε) - arctan ((a - s) / ε))` against the measures. For `ε ↓ 0` it tends to the
integral of `π (sign (b - s) - sign (a - s))`, and this function tends to `2 π` on `(0, ∞)` and to
zero on `(-∞, 0]` for `a ↓ 0`, `b → ∞`.
-/

open MeasureTheory Filter Topology Set

public section

namespace MolecularGround

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private lemma integrable_inv_sub {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun s : ℝ => ((s : ℂ) - z)⁻¹) μ := by
  have h (s : ℝ) : |z.im| ≤ ‖(s : ℂ) - z‖ := by
    simpa using Complex.abs_im_le_norm ((s : ℂ) - z)
  have h0 (s : ℝ) : (s : ℂ) - z ≠ 0 := norm_pos_iff.1 ((abs_pos.2 hz).trans_le (h s))
  exact .of_bound (by fun_prop (disch := exact h0 _)) |z.im|⁻¹ (.of_forall fun s => by
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.2 hz) (h s))

/-- The jump of the transform of one measure. -/
private lemma jump_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ s : ℝ, ((s : ℂ) - (x + ε * Complex.I))⁻¹ ∂μ) - ∫ s : ℝ, ((s : ℂ) - (x - ε * Complex.I))⁻¹ ∂μ
      = Complex.I * ((∫ s, 2 * ε / ((x - s) ^ 2 + ε ^ 2) ∂μ : ℝ) : ℂ) := by
  rw [← integral_sub (integrable_inv_sub (by simpa using hε.ne'))
    (integrable_inv_sub (by simpa using hε.ne')), ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have h (σ : ℝ) (hσ : σ ≠ 0) : (s : ℂ) - (x + σ * Complex.I) ≠ 0 := fun h => by
    simpa [hσ] using congrArg Complex.im h
  have h1 := h ε hε.ne'
  have h2 : (s : ℂ) - (x - ε * Complex.I) ≠ 0 := by
    simpa [sub_eq_add_neg] using h (-ε) (neg_ne_zero.2 hε.ne')
  have h3 : ((x : ℂ) - s) ^ 2 + ε ^ 2 ≠ 0 := by
    have : (0 : ℝ) < (x - s) ^ 2 + ε ^ 2 := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp
  linear_combination (2 * ε ^ 3 * Complex.I) * Complex.I_sq

private lemma norm_kernel_le {ε : ℝ} (hε : 0 < ε) (y : ℝ) : ‖2 * ε / (y ^ 2 + ε ^ 2)‖ ≤ 2 / ε := by
  rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hε]
  nlinarith [sq_nonneg y]

private lemma continuous_integral_kernel {ε : ℝ} (hε : 0 < ε) :
    Continuous fun x => ∫ s, 2 * ε / ((x - s) ^ 2 + ε ^ 2) ∂μ :=
  continuous_of_dominated (fun x => Continuous.aestronglyMeasurable
      (by fun_prop (disch := intro s; positivity)))
    (fun x => .of_forall fun s => norm_kernel_le hε (x - s)) (integrable_const _)
    (.of_forall fun s => by fun_prop (disch := intro x; positivity))

private lemma integral_kernel {ε : ℝ} (hε : 0 < ε) (a b s : ℝ) :
    ∫ x in a..b, 2 * ε / ((x - s) ^ 2 + ε ^ 2) =
      2 * (Real.arctan ((b - s) / ε) - Real.arctan ((a - s) / ε)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => 2 * Real.arctan ((x - s) / ε)), ← mul_sub]
  · intro x _
    have h := ((((hasDerivAt_id x).sub_const s).div_const ε).arctan).const_mul 2
    simp only [id_eq] at h
    convert h using 1
    field_simp
    ring
  · exact (Continuous.intervalIntegrable (by fun_prop (disch := intro x; positivity)) _ _)

private lemma tendsto_arctan_div (y : ℝ) :
    Tendsto (fun ε => Real.arctan (y / ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2 * Real.sign y)) := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [Real.sign_of_neg h, mul_neg_one]
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg h)
  · simp
  · rw [Real.sign_of_pos h, mul_one]
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop h)

/-- The integral of the jump over an interval. -/
private lemma tendsto_integral_jump {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun ε => ∫ x in a..b, ∫ s, 2 * ε / ((x - s) ^ 2 + ε ^ 2) ∂μ) (𝓝[>] 0)
      (𝓝 (Real.pi * ∫ s, (Real.sign (b - s) - Real.sign (a - s)) ∂μ)) := by
  have h1 : ∀ ε ∈ Ioi (0 : ℝ), ∫ s, 2 * (Real.arctan ((b - s) / ε) - Real.arctan ((a - s) / ε)) ∂μ
      = ∫ x in a..b, ∫ s, 2 * ε / ((x - s) ^ 2 + ε ^ 2) ∂μ := by
    intro ε hε
    have hε : 0 < ε := hε
    simp_rw [← integral_kernel hε, intervalIntegral.integral_of_le hab]
    refine integral_integral_swap (f := fun s x => 2 * ε / ((x - s) ^ 2 + ε ^ 2)) ?_
    refine .of_bound (Continuous.aestronglyMeasurable
      (by unfold Function.uncurry; fun_prop (disch := intro x; positivity))) (2 / ε)
      (.of_forall fun p => norm_kernel_le hε (p.2 - p.1))
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono h1) ?_
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * Real.pi)
    (.of_forall fun ε => by fun_prop) (.of_forall fun ε => .of_forall fun s => ?_)
    (integrable_const _) (.of_forall fun s => ?_)
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.arctan_lt_pi_div_two ((b - s) / ε),
      Real.neg_pi_div_two_lt_arctan ((b - s) / ε), Real.arctan_lt_pi_div_two ((a - s) / ε),
      Real.neg_pi_div_two_lt_arctan ((a - s) / ε)]
  · convert ((tendsto_arctan_div (b - s)).sub (tendsto_arctan_div (a - s))).const_mul 2 using 2
    ring

private lemma measurable_sign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_sign_le (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases Real.sign_apply_eq y with h | h | h <;> simp [h]

private lemma tendsto_integral_sign :
    Tendsto (fun n : ℕ => ∫ s, (Real.sign (((n : ℝ) + 1) - s) - Real.sign (((n : ℝ) + 1)⁻¹ - s)) ∂μ)
      atTop (𝓝 (2 * μ.real (Ioi 0))) := by
  have h : ∫ s, (Ioi (0 : ℝ)).indicator (fun _ => (2 : ℝ)) s ∂μ = 2 * μ.real (Ioi 0) := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  rw [← h]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2) (fun n => ?_) (integrable_const _)
    (fun n => .of_forall fun s => ?_) (.of_forall fun s => ?_)
  · exact ((measurable_sign.comp (by fun_prop)).sub
      (measurable_sign.comp (by fun_prop))).aestronglyMeasurable
  · exact (norm_sub_le _ _).trans (by
      linarith [abs_sign_le ((n : ℝ) + 1 - s), abs_sign_le (((n : ℝ) + 1)⁻¹ - s),
        Real.norm_eq_abs (Real.sign ((n : ℝ) + 1 - s)),
        Real.norm_eq_abs (Real.sign (((n : ℝ) + 1)⁻¹ - s))])
  · refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ n : ℕ in atTop, s < (n : ℝ) + 1 :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_gt_atTop s
    rcases le_or_gt s 0 with hs | hs
    · filter_upwards with n
      rw [indicator_of_notMem (by simpa using hs),
        Real.sign_of_pos (by linarith [n.cast_nonneg (α := ℝ)]),
        Real.sign_of_pos (by linarith [show 0 < ((n : ℝ) + 1)⁻¹ by positivity]), sub_self]
    · have h2 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < s := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hs
      filter_upwards [h1, h2] with n h1 h2
      rw [indicator_of_mem (mem_Ioi.2 hs), Real.sign_of_pos (by linarith),
        Real.sign_of_neg (by linarith)]
      norm_num

variable {ι : Type*} [Fintype ι]

/-- If a finite combination of Stieltjes transforms has no jump across the positive axis, then the
same combination of the measures of `(0, ∞)` is zero. -/
theorem sum_measureReal_Ioi_eq_zero_of_jump (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (c : ι → ℂ) {Φ : ℂ → ℂ}
    (hΦ : ∀ z : ℂ, z.im ≠ 0 → Φ z = ∑ i, c i * ∫ s : ℝ, ((s : ℂ) - z)⁻¹ ∂μ i)
    (hjump : TendstoLocallyUniformlyOn
      (fun (ε x : ℝ) => Φ (x + ε * Complex.I) - Φ (x - ε * Complex.I)) 0 (𝓝[>] 0) (Ioi 0)) :
    ∑ i, c i * ((μ i).real (Ioi 0) : ℂ) = 0 := by
  have hsign {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ∑ i, c i * ((∫ s, (Real.sign (b - s) - Real.sign (a - s)) ∂μ i : ℝ) : ℂ) = 0 := by
    have h1 : Tendsto (fun ε : ℝ => ∫ x in a..b, (Φ (x + ε * Complex.I) - Φ (x - ε * Complex.I)))
        (𝓝[>] 0) (𝓝 0) := by
      have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).1 hjump (Icc a b)
        (fun x hx => ha.trans_le hx.1) isCompact_Icc
      refine Metric.tendsto_nhds.2 fun δ hδ => ?_
      have hd : 0 < δ / (b - a + 1) := div_pos hδ (by linarith)
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu _ hd] with ε h
      rw [dist_zero_right]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / (b - a + 1))
        fun x hx => ?_).trans_lt ?_
      · rw [uIoc_of_le hab] at hx
        simpa [dist_comm, dist_eq_norm] using (h x (Ioc_subset_Icc_self hx)).le
      · rw [abs_of_nonneg (sub_nonneg.2 hab), div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
    have h2 : Tendsto (fun ε : ℝ => ∑ i, c i * (Complex.I *
        ((∫ x in a..b, ∫ s, 2 * ε / ((x - s) ^ 2 + ε ^ 2) ∂μ i : ℝ) : ℂ))) (𝓝[>] 0)
        (𝓝 (∑ i, c i * (Complex.I *
          ((Real.pi * ∫ s, (Real.sign (b - s) - Real.sign (a - s)) ∂μ i : ℝ) : ℂ)))) :=
      tendsto_finsetSum _ fun i _ => ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_integral_jump hab)).const_mul _ |>.const_mul _
    have h3 : (fun ε : ℝ => ∫ x in a..b, (Φ (x + ε * Complex.I) - Φ (x - ε * Complex.I)))
        =ᶠ[𝓝[>] 0] fun ε => ∑ i, c i * (Complex.I *
          ((∫ x in a..b, ∫ s, 2 * ε / ((x - s) ^ 2 + ε ^ 2) ∂μ i : ℝ) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      have h (x : ℝ) : Φ (x + ε * Complex.I) - Φ (x - ε * Complex.I) = ∑ i, c i * (Complex.I *
          ((∫ s, 2 * ε / ((x - s) ^ 2 + ε ^ 2) ∂μ i : ℝ) : ℂ)) := by
        rw [hΦ _ (by simpa using hε.ne'), hΦ _ (by simpa using hε.ne'), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, jump_eq hε]
      have hc (i : ι) : Continuous fun x : ℝ => c i * (Complex.I *
          ((∫ s, 2 * ε / ((x - s) ^ 2 + ε ^ 2) ∂μ i : ℝ) : ℂ)) :=
        continuous_const.mul (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_integral_kernel hε)))
      simp_rw [h]
      rw [intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable _ _]
      simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have h4 := tendsto_nhds_unique (h1.congr' h3) h2
    have h5 : (Complex.I * Real.pi) *
        ∑ i, c i * ((∫ s, (Real.sign (b - s) - Real.sign (a - s)) ∂μ i : ℝ) : ℂ) = 0 := by
      rw [h4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    exact (mul_eq_zero.1 h5).resolve_left (by simp [Real.pi_ne_zero])
  have h1 : Tendsto (fun n : ℕ => ∑ i, c i * ((∫ s, (Real.sign (((n : ℝ) + 1) - s) -
      Real.sign (((n : ℝ) + 1)⁻¹ - s)) ∂μ i : ℝ) : ℂ)) atTop
      (𝓝 (∑ i, c i * ((2 * (μ i).real (Ioi 0) : ℝ) : ℂ))) :=
    tendsto_finsetSum _ fun i _ =>
      ((Complex.continuous_ofReal.tendsto _).comp tendsto_integral_sign).const_mul _
  have h2 (n : ℕ) : ∑ i, c i * ((∫ s, (Real.sign (((n : ℝ) + 1) - s) -
      Real.sign (((n : ℝ) + 1)⁻¹ - s)) ∂μ i : ℝ) : ℂ) = 0 :=
    hsign (by positivity) (by
      have : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      exact (inv_le_one_of_one_le₀ this).trans this)
  simp_rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
  have h4 : (2 : ℂ) * ∑ i, c i * ((μ i).real (Ioi 0) : ℂ) = 0 := by
    rw [← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  exact (mul_eq_zero.1 h4).resolve_left two_ne_zero

/-- If there is no jump across the positive axis, and the combination of the measures is zero on
`(-∞, 0)` and has no mass at `0`, then the combination of the total masses is zero. -/
theorem sum_measureReal_univ_eq_zero_of_jump (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (c : ι → ℂ) {Φ : ℂ → ℂ}
    (hΦ : ∀ z : ℂ, z.im ≠ 0 → Φ z = ∑ i, c i * ∫ s : ℝ, ((s : ℂ) - z)⁻¹ ∂μ i)
    (hjump : TendstoLocallyUniformlyOn
      (fun (ε x : ℝ) => Φ (x + ε * Complex.I) - Φ (x - ε * Complex.I)) 0 (𝓝[>] 0) (Ioi 0))
    (hzero : ∀ i, μ i {0} = 0) (hneg : ∑ i, c i * ((μ i).real (Iio 0) : ℂ) = 0) :
    ∑ i, c i * ((μ i).real univ : ℂ) = 0 := by
  have h (i : ι) : (μ i).real univ = (μ i).real (Iio 0) + (μ i).real (Ioi 0) := by
    rw [← measureReal_add_measureReal_compl (measurableSet_Iio (a := (0 : ℝ))), compl_Iio,
      ← Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton _),
      measureReal_def (μ i) {0}, hzero i]
    simp
  simp_rw [h, Complex.ofReal_add, mul_add]
  rw [Finset.sum_add_distrib, hneg, sum_measureReal_Ioi_eq_zero_of_jump μ c hΦ hjump, add_zero]

end MolecularGround
