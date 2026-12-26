module

public import MolecularGround.Analysis.WeakLimits
public import MolecularGround.Recenter
public import MolecularGround.Statements.Shared

/-!
# Local compactness

This file proves `LocalCompactness`. A sequence that is bounded in `H¹` has a subsequence that
converges weakly in `L²` together with its gradients, by the theorem of Banach and Alaoglu
(`exists_weakLimit`). Let `h k` be the difference of the subsequence and its limit. Its average
`∫ ζ(z) h k (x + z) dz` tends to zero for every `x` and is bounded, so it tends to zero in `L²` on
every ball. In `L²` the average differs from `h k` by no more than a constant times the radius of
the support of `ζ`, for all `k` at once (`HasH1Gradient.integral_sq_average_sub_le`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround

variable {d : ℕ}

/-- If `h k` tends to zero weakly in `L²`, then its averages tend to zero in `L²` on every ball. -/
private lemma tendsto_average {h : ℕ → EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ k, MemLp (h k) 2 volume) {B : ℝ} (hB : ∀ k, ∫ x, ‖h k x‖ ^ 2 ≤ B)
    (hw : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, MemLp w 2 volume →
      Tendsto (fun k => ∫ x, w x • h k x) atTop (𝓝 0))
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ : IsTest ζ) (R : ℝ) :
    Tendsto (fun k => ∫ x in Metric.ball 0 R, ‖translationAverage ζ id (h k) x‖ ^ 2) atTop
      (𝓝 0) := by
  have h1 : ∀ x k, translationAverage ζ id (h k) x = ∫ y, ζ (y - x) • h k y := fun x k => by
    rw [← integral_add_left_eq_self _ x]
    simp [translationAverage]
  have h2 : ∀ x, IsTest fun y => ζ (y - x) := fun x => by
    simpa only [sub_eq_add_neg] using hζ.translate (-x)
  obtain ⟨A, hA⟩ := hζ.smooth.continuous.bounded_above_of_compact_support hζ.compact
  have h3 : Integrable ζ := hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have h4 : ∀ k x, ‖translationAverage ζ id (h k) x‖ ^ 2 ≤ (∫ z, |ζ z|) * (A * B) := by
    intro k x
    have h5 : Integrable fun y => ‖h k y‖ ^ 2 := (hh k).integrable_norm_pow two_ne_zero
    have h6 : Integrable fun z => ‖h k (x + z)‖ ^ 2 := h5.comp_add_left x
    have h7 : Integrable fun z => |ζ z| * ‖h k (x + z)‖ ^ 2 :=
      h6.bdd_mul h3.abs.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hA z)
    refine (sq_norm_integral_smul_le h3 ((hh k).aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume x)) h7).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun z => abs_nonneg _)
    refine (integral_mono h7 (h6.const_mul A) fun z =>
      mul_le_mul_of_nonneg_right (hA z) (sq_nonneg _)).trans ?_
    rw [integral_const_mul, integral_add_left_eq_self fun y => ‖h k y‖ ^ 2]
    exact mul_le_mul_of_nonneg_left (hB k) hA0
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  have h5 := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))
    (F := fun k x => ‖translationAverage ζ id (h k) x‖ ^ 2) (f := fun _ => 0)
    (fun _ => (∫ z, |ζ z|) * (A * B))
    (fun k => ((memLp_translationAverage measurable_id h3 (hh k)).1.aestronglyMeasurable.norm.pow
      2).restrict) (integrable_const _)
    (fun k => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h4 k x)
    (ae_of_all _ fun x => by
      have h6 := (hw _ (h2 x).memLp).norm.pow 2
      simp only [← h1 x] at h6
      simpa using h6)
  simpa using h5

/-- **Local compactness.** -/
theorem localCompactness : LocalCompactness := by
  intro d f g C hf hb
  have hle : ∀ v : EuclideanSpace ℝ (Fin d) → ℂ, eLpNorm v 2 volume ≤ C →
      (eLpNorm v 2 volume).toReal ≤ C := fun v hv => ENNReal.toReal_mono ENNReal.coe_ne_top hv
  obtain ⟨φ, u, hφ, hu, hw, -⟩ := exists_weakLimit (𝕜 := ℂ) (κ := Option (Fin d))
    (v := fun o k => o.elim (f k) fun i => g k i) (C := C)
    (fun o k => by cases o; exacts [(hf k).memLp, (hf k).memLp_gradient _])
    (fun o k => by cases o; exacts [hle _ (hb k).1, hle _ ((hb k).2 _)])
  replace hw : ∀ o (w : EuclideanSpace ℝ (Fin d) → ℝ), MemLp w 2 volume → Tendsto
      (fun k => ∫ x, w x • o.elim (f (φ k)) (fun i => g (φ k) i) x) atTop
      (𝓝 (∫ x, w x • u o x)) := fun o w hw' => by
    have h1 : ∀ z : EuclideanSpace ℝ (Fin d) → ℂ,
        star (∫ x, ⟪z x, (RCLike.ofReal (w x) : ℂ) • (1 : ℂ)⟫_ℂ) = ∫ x, w x • z x := fun z => by
      rw [← starRingEnd_apply, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [RCLike.inner_apply]
    simpa only [Function.comp_def, h1] using (continuous_star.tendsto _).comp (hw o w 1 hw')
  refine ⟨φ, u none, hφ, hu none, fun R => ?_⟩
  have h0 : HasH1Gradient (u none) fun i => u (some i) := by
    refine ⟨hu none, fun i => hu _, fun η hη i => ?_⟩
    refine tendsto_nhds_unique (hw none _ (hη.partialDeriv i).memLp) ?_
    refine ((hw (some i) η hη.memLp).neg).congr fun k => ?_
    exact ((hf (φ k)).weak η hη i).symm
  set h : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun k x => f (φ k) x - u none x
  have h1 : ∀ k, HasH1Gradient (h k) fun i x => g (φ k) i x - u (some i) x :=
    fun k => (hf (φ k)).sub h0
  -- one bound for all these functions and their gradients
  set B : ℝ := ∑ o, (C + (eLpNorm (u o) 2 volume).toReal) ^ 2
  have hB : ∀ (v : EuclideanSpace ℝ (Fin d) → ℂ) (o : Option (Fin d)), MemLp v 2 volume →
      eLpNorm v 2 volume ≤ C → ∫ x, ‖v x - u o x‖ ^ 2 ≤ B := fun v o hv hv' => by
    refine le_trans ?_ (Finset.single_le_sum (fun o _ => sq_nonneg _) (Finset.mem_univ o))
    refine (toReal_eLpNorm_sq (hv.sub (hu o))).symm.trans_le
      (pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2)
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hv.eLpNorm_ne_top,
      (hu o).eLpNorm_ne_top⟩) (eLpNorm_sub_le (by norm_num))).trans ?_
    rw [ENNReal.toReal_add hv.eLpNorm_ne_top (hu o).eLpNorm_ne_top]
    exact add_le_add_left (hle v hv') _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun o _ => sq_nonneg _
  have h2 : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, MemLp w 2 volume →
      Tendsto (fun k => ∫ x, w x • h k x) atTop (𝓝 0) := fun w hw' => by
    have h3 := (hw none w hw').sub_const (∫ x, w x • u none x)
    rw [sub_self] at h3
    refine h3.congr fun k => ?_
    simp only [h, smul_sub]
    exact (integral_sub (L2Limit.integrable_smul hw' (hf (φ k)).memLp)
      (L2Limit.integrable_smul hw' (hu none))).symm
  have h3 : Tendsto (fun k => ∫ x in Metric.ball 0 R, ‖h k x‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun k =>
      ha.trans_le (integral_nonneg fun x => sq_nonneg _), fun ε hε => ?_⟩
    obtain ⟨r, hr, hr'⟩ : ∃ r > 0, 2 * (d * (d * (r ^ 2 * B))) < ε / 2 := by
      have h4 : Tendsto (fun r : ℝ => 2 * (d * (d * (r ^ 2 * B)))) (𝓝[>] 0) (𝓝 0) := by
        have h5 : Continuous fun r : ℝ => 2 * (d * (d * (r ^ 2 * B))) := by fun_prop
        simpa using (h5.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ((h4.eventually_lt_const (half_pos hε)).and self_mem_nhdsWithin).exists.imp
        fun r hr => ⟨hr.2, hr.1⟩
    obtain ⟨ζ, hζ, hζ1, hζr⟩ := exists_mollifier (d := d) hr
    have h4 := tendsto_average (fun k => (h1 k).memLp) (fun k => hB _ none (hf _).memLp (hb _).1)
      h2 hζ R
    filter_upwards [(h4.const_mul 2).eventually_lt_const (u := ε / 2) (by simpa using hε)]
      with k hk
    have h5 := (h1 k).integral_sq_average_sub_le (J := ContinuousLinearMap.id ℝ _) hζ hζ1
    have h6 : MemLp (translationAverage ζ id (h k)) 2 volume := (memLp_translationAverage
      measurable_id (hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact)
      (h1 k).memLp).1
    have h7 : ∫ x, ‖translationAverage ζ id (h k) x - h k x‖ ^ 2 ≤ d * (d * (r ^ 2 * B)) := by
      refine h5.trans ?_
      rw [Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
      refine (Finset.sum_le_card_nsmul Finset.univ _ (r ^ 2 * B) fun i _ => ?_).trans_eq (by simp)
      exact mul_le_mul (pow_le_pow_left₀ (integral_nonneg fun z => abs_nonneg _) (hζr i) 2)
        (hB _ (some i) ((hf _).memLp_gradient i) ((hb _).2 i))
        (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _)
    have h8 := (h6.sub (h1 k).memLp).integrable_norm_pow two_ne_zero
    have h9 := (h6.integrable_norm_pow two_ne_zero).integrableOn (s := Metric.ball 0 R)
    have h10 : ∫ x in Metric.ball 0 R, ‖h k x‖ ^ 2 ≤
        2 * (∫ x in Metric.ball 0 R, ‖translationAverage ζ id (h k) x‖ ^ 2) +
          2 * ∫ x in Metric.ball 0 R, ‖translationAverage ζ id (h k) x - h k x‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine le_trans (integral_mono ((h1 k).memLp.integrable_norm_pow two_ne_zero).integrableOn
        ((h9.const_mul 2).add (h8.integrableOn.const_mul 2)) fun x => ?_)
        (integral_add (h9.const_mul 2) (h8.integrableOn.const_mul 2)).le
      set a := translationAverage ζ id (h k) x
      have h11 := parallelogram_law_with_norm ℝ a (a - h k x)
      rw [sub_sub_cancel] at h11
      change ‖h k x‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖a - h k x‖ ^ 2
      nlinarith [mul_self_nonneg ‖a + (a - h k x)‖]
    have h11 := setIntegral_le_integral (s := Metric.ball 0 R) h8
      (ae_of_all _ fun x => sq_nonneg _)
    have h12 : ∫ x in Metric.ball 0 R, ‖translationAverage ζ id (h k) x - h k x‖ ^ 2 ≤
        d * (d * (r ^ 2 * B)) := h11.trans h7
    linarith
  -- back to the norm of the statement
  have h4 : ∀ k, (eLpNorm (h k) 2 (volume.restrict (Metric.ball 0 R))).toReal =
      √(∫ x in Metric.ball 0 R, ‖h k x‖ ^ 2) := fun k => by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, toReal_eLpNorm_sq ((h1 k).memLp.restrict _)]
  refine (ENNReal.tendsto_toReal_zero_iff fun k =>
    ((h1 k).memLp.restrict (Metric.ball 0 R)).eLpNorm_ne_top).1 ?_
  simp only [h4]
  simpa using h3.sqrt

end MolecularGround
