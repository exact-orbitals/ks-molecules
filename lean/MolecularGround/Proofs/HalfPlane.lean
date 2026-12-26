module

public import MolecularGround.Statements.Shared
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Half plane

This file proves `HalfPlaneLemma`. For `1 ≤ |z| ≤ R` multiply `f` by `exp (a F_R)` with
`F_R(z) = z (log R - log z) - 4 z + 2 z² / R - log R` and a small `a > 0`. The product is bounded on
the boundary of the half annulus, with a bound that does not depend on `R`. By the maximum principle
this holds inside too. At a real `z > 1` the factor grows without bound for `R → ∞`, so `f z = 0`.
The identity theorem gives the rest.
-/

open Complex Set Filter Topology

public section

namespace MolecularGround

/-- The exponent of the factor. -/
private noncomputable def annulusExponent (R : ℝ) (z : ℂ) : ℂ :=
  z * (Real.log R - log z) - 4 * z + 2 * z ^ 2 / R - Real.log R

private lemma annulusExponent_re (R : ℝ) (z : ℂ) : (annulusExponent R z).re =
    z.re * (Real.log R - Real.log ‖z‖) + z.im * arg z - 4 * z.re +
      2 * (z.re ^ 2 - z.im ^ 2) / R - Real.log R := by
  have h1 : 2 * z ^ 2 / R = ((2 / R : ℝ) : ℂ) * (z * z) := by
    push_cast
    ring
  rw [annulusExponent, h1]
  simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, log_re, log_im, sub_im, zero_mul,
    show (4 : ℂ).re = 4 from rfl, show (4 : ℂ).im = 0 from rfl]
  ring

variable {f : ℂ → ℂ} {C c : ℝ}

private lemma norm_mul_exp_le (hc : 0 < c)
    (hd : DifferentiableOn ℂ f {z | 0 < z.re ∧ 1 < ‖z‖})
    (hf : ContinuousOn f {z | 0 ≤ z.re ∧ 1 ≤ ‖z‖}) (hC : ∀ z, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖f z‖ ≤ C)
    (hdec : ∀ z, z.re = 0 → 1 ≤ ‖z‖ → ‖f z‖ ≤ C * Real.exp (-c * ‖z‖)) {R : ℝ} {z : ℂ}
    (hz : 0 < z.re) (hz1 : 1 < ‖z‖) (hzR : ‖z‖ < R) :
    ‖f z‖ * Real.exp (2 * c / Real.pi * (annulusExponent R z).re) ≤
      C * Real.exp (2 * c / Real.pi * (Real.pi / 2 + 2)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z hz.le hz1.le)
  have hR : 1 < R := hz1.trans hzR
  have hR0 : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR.le
  set a := 2 * c / Real.pi
  have ha : 0 < a := by positivity
  have hac : a * (Real.pi / 2) = c := by
    simp only [a]
    field_simp
  let U : Set ℂ := {z | 0 < z.re ∧ 1 < ‖z‖ ∧ ‖z‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hUc : closure U ⊆ {z | 0 ≤ z.re ∧ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩)
      ((isClosed_le continuous_const continuous_re).inter
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)))
  have hslit : ∀ w : ℂ, 0 ≤ w.re → 1 ≤ ‖w‖ → w ∈ slitPlane := fun w hw hw' => by
    rcases hw.lt_or_eq with h | h
    · exact .inl h
    · refine .inr fun h' => ?_
      rw [Complex.ext (z := w) (w := 0) h.symm h', norm_zero] at hw'
      linarith
  have hnorm : ∀ w, ‖f w * exp (a * annulusExponent R w)‖ =
      ‖f w‖ * Real.exp (a * (annulusExponent R w).re) := fun w => by
    rw [norm_mul, norm_exp, re_ofReal_mul]
  have h1 := norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => f w * exp (a * annulusExponent R w)) (U := U)
    (C := C * Real.exp (a * (Real.pi / 2 + 2))) (z := z) ?_ ?_ (fun w hw => ?_)
    (subset_closure ⟨hz, hz1, hzR⟩)
  · rwa [hnorm] at h1
  · exact (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset
      fun w (hw : w ∈ U) => by simpa using hw.2.2
  · refine ⟨(hd.mono fun w (hw : w ∈ U) => ⟨hw.1, hw.2.1⟩).mul fun w hw => ?_,
      (hf.mono fun w hw => ⟨(hUc hw).1, (hUc hw).2.1⟩).mul fun w hw => ?_⟩
    · have h2 := hslit w hw.1.le hw.2.1.le
      unfold annulusExponent
      exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact h2))
    · have h2 := hslit w (hUc hw).1 (hUc hw).2.1
      unfold annulusExponent
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h2))
  · -- the boundary
    rw [hU.frontier_eq] at hw
    obtain ⟨hw0, hw1, hwR⟩ := hUc hw.1
    have h2 : w.im * arg w ≤ ‖w‖ * (Real.pi / 2) := (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul (abs_im_le_norm w) (abs_arg_le_pi_div_two_iff.2 hw0)
        (abs_nonneg _) (norm_nonneg _)))
    have h3 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      ring
    have h4 : w.re ≤ ‖w‖ := re_le_norm w
    rw [hnorm, annulusExponent_re]
    rcases hw0.lt_or_eq with h5 | h5
    · refine mul_le_mul (hC w hw0 hw1) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha.le))
        (Real.exp_pos _).le hC0
      rcases hw1.lt_or_eq with h6 | h6
      · -- the large circle
        have h7 : ‖w‖ = R := le_antisymm hwR (not_lt.1 fun h => hw.2 ⟨h5, h6, h⟩)
        have h8 : 2 * (w.re ^ 2 - w.im ^ 2) / R ≤ 4 * w.re - 2 * R := by
          rw [div_le_iff₀ hR0]
          rw [h7] at h3 h4
          nlinarith [mul_le_mul_of_nonneg_left h4 hw0]
        rw [h7] at h2
        rw [h7, sub_self, mul_zero]
        nlinarith [Real.pi_lt_four]
      · -- the unit circle
        rw [← h6] at h2 h3 h4
        have h8 : 2 * (w.re ^ 2 - w.im ^ 2) / R ≤ 2 := by
          rw [div_le_iff₀ hR0]
          nlinarith [sq_nonneg w.im]
        rw [← h6, Real.log_one, sub_zero]
        nlinarith
    · -- the imaginary edges
      refine (mul_le_mul_of_nonneg_right (hdec w h5.symm hw1) (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
      have h8 : 2 * (w.re ^ 2 - w.im ^ 2) / R ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by rw [← h5]; nlinarith [sq_nonneg w.im]) hR0.le
      have h9 : a * (w.re * (Real.log R - Real.log ‖w‖) + w.im * arg w - 4 * w.re +
          2 * (w.re ^ 2 - w.im ^ 2) / R - Real.log R) ≤ a * (‖w‖ * (Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left (by rw [← h5] at h8 ⊢; linarith) ha.le
      have h10 : 0 ≤ a * (Real.pi / 2 + 2) := by positivity
      rw [mul_left_comm, hac] at h9
      linarith

/-- **Half plane.** -/
theorem halfPlaneLemma : HalfPlaneLemma := by
  intro f C c hc hd hf hC hdec
  have h0 : IsOpen {z : ℂ | 0 < z.re ∧ 1 < ‖z‖} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_norm)
  -- the function vanishes at real points
  have h1 : ∀ x : ℝ, 1 < x → f x = 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    set a := 2 * c / Real.pi
    have ha : 0 < a := by positivity
    have hxn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg hx0.le]
    have h2 : ∀ᶠ R in atTop, ‖f x‖ ≤ C * Real.exp (a * (Real.pi / 2 + 2)) *
        Real.exp (-(a * ((x - 1) * Real.log R - (x * Real.log x + 4 * x)))) := by
      filter_upwards [eventually_gt_atTop x] with R hR
      have h3 := norm_mul_exp_le (R := R) (z := x) hc hd hf hC hdec (by simpa using hx0)
        (by rwa [hxn]) (by rwa [hxn])
      rw [annulusExponent_re, hxn] at h3
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
        ha.le)) (norm_nonneg _)) h3
      have h4 : 0 ≤ 2 * (x ^ 2 - 0 ^ 2) / R :=
        div_nonneg (by linarith [sq_nonneg x]) (by linarith)
      simp only [ofReal_re, ofReal_im, zero_mul]
      linarith
    have h3 : Tendsto (fun R => C * Real.exp (a * (Real.pi / 2 + 2)) *
        Real.exp (-(a * ((x - 1) * Real.log R - (x * Real.log x + 4 * x))))) atTop
        (𝓝 (C * Real.exp (a * (Real.pi / 2 + 2)) * 0)) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul _
      exact (tendsto_atTop_add_const_right _ _
        (Real.tendsto_log_atTop.const_mul_atTop (by linarith))).const_mul_atTop ha
    rw [mul_zero] at h3
    exact norm_le_zero_iff.1 (ge_of_tendsto h3 h2)
  -- the identity theorem
  have h3 : IsPreconnected {z : ℂ | 0 < z.re ∧ 1 < ‖z‖} := by
    have h4 : {z : ℂ | 0 < z.re ∧ 1 < ‖z‖} =
        exp '' (Ioi 0 ×ℂ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        have h5 : z ≠ 0 := by
          rintro rfl
          simp at hz
        exact ⟨log z, ⟨by simpa [log_re] using Real.log_pos hz',
          abs_lt.1 (by simpa [log_im] using abs_arg_lt_pi_div_two_iff.2 (.inl hz))⟩, exp_log h5⟩
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [exp_re]
          exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hw')
        · rw [norm_exp]
          exact Real.one_lt_exp_iff.2 hw
    rw [h4]
    exact (((convex_Ioi (0 : ℝ)).linear_preimage reLm).inter
      ((convex_Ioo _ _).linear_preimage imLm)).isPreconnected.image _ continuous_exp.continuousOn
  have h5 : EqOn f 0 {z : ℂ | 0 < z.re ∧ 1 < ‖z‖} :=
    (hd.analyticOnNhd h0).eqOn_zero_of_preconnected_of_frequently_eq_zero h3 (z₀ := 2)
      ⟨by simp, by simp⟩ (by
        have h6 : Tendsto (fun t : ℝ => ((2 + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 2) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Continuous fun t : ℝ => ((2 + t : ℝ) : ℂ) := by fun_prop
            simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
            have h7 := congrArg re h
            simp at h7
            linarith
        refine h6.frequently (Eventually.frequently ?_)
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact h1 _ (by linarith))
  -- the boundary
  intro z hz hz'
  have h6 : Tendsto (fun ε : ℝ => (1 + ε) * z + ε) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun ε : ℝ => (1 + ε : ℂ) * z + ε := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h7 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ((1 + ε : ℂ) * z + ε).re ∧ 1 < ‖(1 + ε : ℂ) * z + ε‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have h9 : ((1 + ε : ℂ) * z + ε).re = (1 + ε) * z.re + ε := by simp
    have h10 : ((1 + ε : ℂ) * z + ε).im = (1 + ε) * z.im := by simp
    refine ⟨by rw [h9]; positivity, ?_⟩
    rw [← one_lt_sq_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq, normSq_apply, h9, h10]
    have h11 : 1 ≤ z.re * z.re + z.im * z.im := by
      rw [← normSq_apply, normSq_eq_norm_sq]
      exact one_le_pow₀ hz'
    nlinarith [mul_nonneg hε'.le hz, mul_nonneg (mul_nonneg hε'.le hε'.le) hz,
      mul_le_mul_of_nonneg_left h11 (sq_nonneg (1 + ε)), sq_nonneg ε]
  have h8 : Tendsto (fun ε : ℝ => f ((1 + ε) * z + ε)) (𝓝[>] 0) (𝓝 (f z)) :=
    (hf z ⟨hz, hz'⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨h6, h7.mono fun ε h => ⟨h.1.le, h.2.le⟩⟩)
  exact tendsto_nhds_unique (h8.congr' (h7.mono fun ε h => h5 h)) tendsto_const_nhds

end MolecularGround
