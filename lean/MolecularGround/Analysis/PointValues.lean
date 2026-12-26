module

public import MolecularGround.Analysis.MassNearSet
public import MolecularGround.Analysis.Pole
public import MolecularGround.Statements.Density

/-!
# Values at almost every point

For `r → 0` the kernel `r² / (|x - c| (|x - c|² + r²)²)` has a bounded integral and concentrates at
`c`. So its integral against `|f - f(c)|` tends to zero for almost every `c`
(`ae_tendsto_integral_kernel`). The Laplacian of a test function with a pole at `c` is such a kernel
up to better terms, so an equation for `f` gives bounds of `f` almost everywhere.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- The kernel `r² / (|x - c| (|x - c|² + r²)²)`. -/
def pointKernel (c : R3) (r : ℝ) (x : R3) : ℝ := r ^ 2 / (‖x - c‖ * (‖x - c‖ ^ 2 + r ^ 2) ^ 2)

lemma pointKernel_nonneg (c : R3) (r : ℝ) (x : R3) : 0 ≤ pointKernel c r x := by
  unfold pointKernel
  positivity

lemma measurable_pointKernel (c : R3) (r : ℝ) : Measurable (pointKernel c r) := by
  unfold pointKernel
  fun_prop

lemma ae_norm_sub_pos (c : R3) : ∀ᵐ x : R3, 0 < ‖x - c‖ := by
  filter_upwards [Measure.ae_ne volume c] with x hx
  exact norm_pos_iff.2 (sub_ne_zero.2 hx)

/-- The integrals of the kernels are bounded. -/
lemma exists_integral_pointKernel_le : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (c : R3) (r : ℝ), 0 < r →
    Integrable (pointKernel c r) ∧ ∫ x, pointKernel c r x ≤ Λ := by
  set I : ℝ≥0∞ := ∫⁻ z : ℝ in Set.Ioi 0, ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2)) *
    volume (ball (0 : R3) 1) with hI
  have hItop : I ≠ ∞ := by
    rw [hI, lintegral_mul_const' _ _ measure_ball_lt_top.ne]
    refine ENNReal.mul_ne_top (ne_of_lt ?_) measure_ball_lt_top.ne
    refine lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
      ((integrable_inv_one_add_sq.const_mul 64).integrableOn (s := Set.Ioi 0)).lintegral_lt_top
    have h2 : z / (1 + z ^ 2) ^ 2 ≤ (1 + z ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity), sq (1 + z ^ 2), inv_mul_cancel_left₀ (by positivity)]
      nlinarith [sq_nonneg (z - 1)]
    linarith
  have key : ∀ (c : R3) (r : ℝ), 0 < r → ∫⁻ x, ENNReal.ofReal (pointKernel c r x) ≤ I := by
    intro c r hr
    refine (lintegral_kernel_le (μ := volume) (f := fun x : R3 => ‖x - c‖) (by fun_prop)
      (ae_norm_sub_pos c) hr).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
    have h1 : {x : R3 | ‖x - c‖ < r * z} = ball c (r * z) := by
      ext x
      simp [dist_eq_norm]
    have h2 : (0 : ℝ) < r * z := by positivity
    rw [h1, Measure.addHaar_ball volume c h2.le]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [mul_comm (ENNReal.ofReal ((r * z) ^ 3)), ENNReal.mul_div_cancel_right
      (by positivity) ENNReal.ofReal_ne_top]
  refine ⟨I.toReal, ENNReal.toReal_nonneg, fun c r hr => ?_⟩
  have hm := (measurable_pointKernel c r).aestronglyMeasurable (μ := volume)
  have h0 : ∀ᵐ x, 0 ≤ pointKernel c r x := ae_of_all _ (pointKernel_nonneg c r)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 ((key c r hr).trans_lt hItop.lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_mono hItop (key c r hr)

variable {F : Type*} [NormedAddCommGroup F]

/-- **Values at almost every point.** -/
theorem ae_tendsto_integral_kernel {f : R3 → F} (hf : LocallyIntegrable f volume) (R : ℝ) :
    ∀ᵐ c,
      (∀ᶠ r in 𝓝[>] 0, Integrable fun x =>
        pointKernel c r x * (ball c R).indicator (fun x => ‖f x - f c‖) x) ∧
      Tendsto (fun r => ∫ x, pointKernel c r x * (ball c R).indicator (fun x => ‖f x - f c‖) x)
        (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with c hc
  have i1 : LocallyIntegrable (fun x => ‖f x - f c‖) volume :=
    fun x => (hf.sub (locallyIntegrable_const _) x).norm
  have i2 : Integrable ((ball c R).indicator fun x => ‖f x - f c‖) :=
    (integrable_indicator_iff measurableSet_ball).2
      ((i1.integrableOn_isCompact (isCompact_closedBall c R)).mono_set ball_subset_closedBall)
  refine tendsto_integral_kernel_mul (f := fun x : R3 => ‖x - c‖) i2
    (fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x) (by fun_prop)
    (ae_norm_sub_pos c) ?_
  have h1 := hc (l := 𝓝[>] (0 : ℝ)) (fun _ => c) (fun r => r) tendsto_id
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => mem_closedBall_self (by linarith))
  have h2 := h1.const_mul (volume.real (closedBall (0 : R3) 1))
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x)
      (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h3 : volume.real (closedBall c r) = r ^ 3 * volume.real (closedBall (0 : R3) 1) := by
      rw [Measure.real, Measure.addHaar_closedBall' volume c hr.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp [Measure.real]
    have h4 : 0 < volume.real (closedBall (0 : R3) 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne
    rw [setAverage_eq, h3, smul_eq_mul, div_le_iff₀ (by positivity)]
    have h5 : volume.real (closedBall (0 : R3) 1) *
        ((r ^ 3 * volume.real (closedBall (0 : R3) 1))⁻¹ *
          ∫ x in closedBall c r, ‖f x - f c‖) * r ^ 3 = ∫ x in closedBall c r, ‖f x - f c‖ := by
      field_simp
    rw [h5]
    have h6 : {x : R3 | ‖x - c‖ < r} = ball c r := by
      ext x
      simp [dist_eq_norm]
    rw [h6]
    calc ∫ x in ball c r, (ball c R).indicator (fun x => ‖f x - f c‖) x
        ≤ ∫ x in ball c r, ‖f x - f c‖ := by
          refine integral_mono i2.integrableOn ((i1.integrableOn_isCompact
            (isCompact_closedBall c r)).mono_set ball_subset_closedBall) fun x => ?_
          exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) x
      _ ≤ _ := setIntegral_mono_set (i1.integrableOn_isCompact (isCompact_closedBall c r))
          (ae_of_all _ fun x => norm_nonneg _) (ae_of_all _ fun x hx => ball_subset_closedBall hx)

end MolecularGround
