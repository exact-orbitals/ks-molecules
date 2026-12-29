module

public import MolecularGround.Analysis.SmallCubes
public import MolecularGround.Fractional.TrimerPenalizedShift

/-! A local Poincaré estimate for the one-center ground-state transform. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Hydrogen

variable (z : R3) {f : R3 → ℝ}

private lemma translated (hf : IsTest f) (τ : R3) (ht : ‖τ‖ < 8) :
    (∫ x in Metric.ball z 4, ‖f (x + τ) - f x‖ ^ 2) ≤
      192 * ∑ i, ∫ x in Metric.ball z 12, ‖partialDeriv i f x‖ ^ 2 := by
  set ζ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1 with hζ
  have hζi : Integrable ζ :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hJ : Measurable fun s : ℝ => s • τ := by fun_prop
  have h6 : ∫ s, |ζ s| = 1 := by
    have h7 : ∀ s, |ζ s| = ζ s := fun s =>
      abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) s)
    simp only [h7]
    rw [hζ, integral_indicator_one measurableSet_Icc]
    simp
  -- The difference is an average of derivatives.
  have h7 : ∀ x, Integrable (fun s : ℝ => ζ s • fderiv ℝ f (x + s • τ) τ) ∧
      f (x + τ) - f x = ∫ s, ζ s • fderiv ℝ f (x + s • τ) τ := by
    intro x
    have hc : Continuous fun s : ℝ => fderiv ℝ f (x + s • τ) τ := by
      have := hf.smooth.continuous_fderiv (by simp)
      fun_prop
    have h8 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (x + s • τ))
        (fderiv ℝ f (x + s • τ) τ) s := fun s _ => by
      have h9 : HasDerivAt (fun s : ℝ => x + s • τ) τ s := by
        simpa using ((hasDerivAt_id s).smul_const τ).const_add x
      exact (hf.smooth.differentiable (by simp) (x + s • τ)).hasFDerivAt.comp_hasDerivAt s h9
    have h10 := intervalIntegral.integral_eq_sub_of_hasDerivAt h8 (hc.intervalIntegrable 0 1)
    have h11 : (fun s : ℝ => ζ s • fderiv ℝ f (x + s • τ) τ) =
        (Set.Icc (0 : ℝ) 1).indicator fun s => fderiv ℝ f (x + s • τ) τ := by
      ext1 s
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · simp only [hζ, Set.indicator_of_mem hs, Pi.one_apply, one_smul]
      · simp only [hζ, Set.indicator_of_notMem hs, zero_smul]
    rw [h11]
    refine ⟨(integrable_indicator_iff measurableSet_Icc).2 hc.continuousOn.integrableOn_Icc, ?_⟩
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, h10]
    simp
  let d (i : Fin 3) := (Metric.ball z 12).indicator (partialDeriv i f)
  have hd i : MemLp (d i) 2 volume := (hf.partialDeriv i).memLp.indicator measurableSet_ball.nullMeasurableSet
  let A (i : Fin 3) := translationAverage ζ (fun s : ℝ => s • τ) (d i)
  have h8 (i : Fin 3) : MemLp (A i) 2 volume ∧
      (∫ x, ‖A i x‖ ^ 2) ≤ ∫ x, ‖d i x‖ ^ 2 := by
    have := memLp_translationAverage hJ hζi (hd i)
    rwa [h6, one_pow, one_mul] at this
  have h9 : ∀ x ∈ Metric.ball z 4, f (x + τ) - f x = ∑ i, τ i • A i x := by
    intro x hx
    have hc : ∀ i, Integrable fun s : ℝ => ζ s • partialDeriv i f (x + s • τ) := fun i => by
      have h10 : (fun s : ℝ => ζ s • partialDeriv i f (x + s • τ)) =
          (Set.Icc (0 : ℝ) 1).indicator fun s => partialDeriv i f (x + s • τ) := by
        ext1 s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
        · simp only [hζ, Set.indicator_of_mem hs, Pi.one_apply, one_smul]
        · simp only [hζ, Set.indicator_of_notMem hs, zero_smul]
      rw [h10]
      have := (contDiff_partialDeriv hf.smooth i).continuous
      exact (integrable_indicator_iff measurableSet_Icc).2
        (by fun_prop : Continuous fun s : ℝ =>
          partialDeriv i f (x + s • τ)).continuousOn.integrableOn_Icc
    rw [(h7 x).2]
    refine Eq.trans ?_ (show ∑ i, τ i • translationAverage ζ (fun s : ℝ => s • τ) (partialDeriv i f) x = ∑ i, τ i • A i x from ?_)
    · simp only [translationAverage, ← integral_smul]
      refine Eq.trans ?_ (integral_finsetSum Finset.univ fun i _ => (hc i).smul (τ i))
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [fderiv_apply_eq_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold A translationAverage
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases h : t ∈ Set.Icc (0:ℝ) 1
    · have hx' : x + t • τ ∈ Metric.ball z 12 := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
        have h1 : ‖t • τ‖ ≤ ‖τ‖ := by
          rw [norm_smul,Real.norm_of_nonneg h.1]
          exact mul_le_of_le_one_left (norm_nonneg _) h.2
        rw [Metric.mem_ball,dist_eq_norm] at hx
        exact (norm_add_le _ _).trans_lt (by linarith)
      simp [d,hx']
    · simp [hζ,h]
  have hA i := (h8 i).1.const_smul (τ i)
  rw [setIntegral_congr_fun measurableSet_ball (fun x hx => congrArg (fun y : ℝ => ‖y‖^2) (h9 x hx))]
  refine (setIntegral_le_integral (memLp_finsetSum Finset.univ (fun i _ => hA i)
    |>.integrable_norm_pow two_ne_zero) (ae_of_all _ (fun _ => sq_nonneg _))).trans ?_
  refine (integral_sq_norm_sum_le hA).trans ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, show (192:ℝ) = 3*64 by norm_num, mul_assoc, Finset.mul_sum _ _ (64 : ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [integral_const_mul]
  have hi : ‖τ i‖ ≤ ‖τ‖ := PiLp.norm_apply_le τ i
  rw [Real.norm_eq_abs] at hi
  have hi' : τ i ^ 2 ≤ 64 := by nlinarith [sq_abs (τ i),abs_nonneg (τ i)]
  have hi'' := (h8 i).2
  have he : (∫ x, ‖d i x‖ ^ 2) = ∫ x in Metric.ball z 12, ‖partialDeriv i f x‖ ^ 2 := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases h : x ∈ Metric.ball z 12 <;> simp [d,h])
  rw [he] at hi''
  simp only [Real.norm_eq_abs,sq_abs] at hi''
  exact mul_le_mul hi' hi'' (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)


def ballVol (r : ℝ) := volume.real (Metric.ball (0:R3) r)

set_option maxHeartbeats 450000 in
private lemma ball_compare (hf : IsTest f) (x : R3) (hx : x ∈ Metric.ball z 4) :
    ballVol 4 * f x ^ 2 - 2 * f x * (∫ y in Metric.ball z 4, f y) ≤
    ∫ τ in Metric.ball (0:R3) 8, ‖f (x+τ) - f x‖ ^ 2 := by
  let B := Metric.ball z 4
  have hfi := hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact (μ := volume)
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hg : Continuous (fun τ => ‖f (x+τ) - f x‖ ^ 2) := by
    have := hf.smooth.continuous
    fun_prop
  have hi : IntegrableOn (fun τ => ‖f (x+τ) - f x‖ ^ 2) (Metric.ball (0:R3) 8) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hs : (fun τ => x + τ) ⁻¹' B ⊆ Metric.ball (0:R3) 8 := by
    intro τ hτ
    have ha := dist_triangle (x+τ) z x
    rw [dist_eq_norm,add_sub_cancel_left,dist_comm z] at ha
    rw [Metric.mem_ball,dist_zero_right]
    change dist (x+τ) z < 4 at hτ
    change dist x z < 4 at hx
    exact ha.trans_lt (by linarith)

  calc
    _ = ∫ y in B, f x ^ 2 - 2 * f x * f y := by
      rw [integral_sub (integrable_const _) (hfi.integrableOn.const_mul _),
        integral_const_mul,setIntegral_const,smul_eq_mul,Measure.addHaar_real_ball_center]
      rfl
    _ ≤ ∫ y in B, ‖f y - f x‖ ^ 2 := by
      have hb : Continuous (fun y => ‖f y - f x‖ ^ 2) := by
        have := hf.smooth.continuous
        fun_prop
      refine integral_mono ((integrable_const _).sub (hfi.integrableOn.const_mul _))
        ((hb.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
          Metric.ball_subset_closedBall) (fun y => ?_)
      simp only [Real.norm_eq_abs,sq_abs]
      nlinarith [sq_nonneg (f y)]
    _ ≤ _ := by
      rw [← (measurePreserving_add_left volume x).setIntegral_preimage_emb
        (Homeomorph.addLeft x).measurableEmbedding]
      exact setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => @hs _)

theorem ball_poincare (hf : IsTest f) :
    ballVol 4 * (∫ x in Metric.ball z 4, f x ^ 2) - 2 * (∫ x in Metric.ball z 4, f x)^2 ≤
      ballVol 8 * (192 * ∑ i, ∫ x in Metric.ball z 12, ‖partialDeriv i f x‖ ^ 2) := by
  let B := Metric.ball z 4
  let T := Metric.ball (0:R3) 8
  have : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hfi := hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact (μ := volume)
  have hi : Integrable (fun p : R3 × R3 => ‖f (p.1 + p.2) - f p.1‖ ^ 2)
      ((volume.restrict B).prod (volume.restrict T)) := by
    have hc : Continuous (fun p : R3 × R3 => ‖f (p.1 + p.2) - f p.1‖ ^ 2) := by
      have := hf.smooth.continuous
      fun_prop
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))).mono_set (Set.prod_mono Metric.ball_subset_closedBall
        Metric.ball_subset_closedBall)
  have h₂ : Integrable (fun x => f x ^ 2) := by
    simpa [Real.norm_eq_abs] using hf.memLp.integrable_norm_pow two_ne_zero
  calc
    _ = ∫ x in B, ballVol 4 * f x ^ 2 - 2 * f x * (∫ y in B, f y) := by
      rw [integral_sub (h₂.integrableOn.const_mul _)
        ((hfi.integrableOn.const_mul _).mul_const _),integral_const_mul,
        integral_mul_const,integral_const_mul]
      unfold B
      ring
    _ ≤ ∫ x in B, ∫ τ in T, ‖f (x + τ) - f x‖ ^ 2 := by
      refine integral_mono_ae ((h₂.integrableOn.const_mul _).sub
        ((hfi.integrableOn.const_mul _).mul_const _)) hi.integral_prod_left ?_
      exact (ae_restrict_mem measurableSet_ball).mono fun x hx => ball_compare z hf x hx
    _ = ∫ τ in T, ∫ x in B, ‖f (x + τ) - f x‖ ^ 2 :=
      integral_integral_swap (f := fun x τ => ‖f (x+τ) - f x‖ ^ 2) hi
    _ ≤ _ := by
      rw [show ballVol 8 = volume.real T from rfl,← smul_eq_mul,← setIntegral_const]
      refine integral_mono_ae hi.integral_prod_right (integrable_const _) ?_
      exact (ae_restrict_mem measurableSet_ball).mono fun τ ht =>
        translated z hf τ (by simpa [Metric.mem_ball] using ht)
end MolecularGround.Fractional.Trimer.Hydrogen
