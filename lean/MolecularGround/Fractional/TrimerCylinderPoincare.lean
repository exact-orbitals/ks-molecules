module

public import MolecularGround.Analysis.SmallCubes
public import MolecularGround.Fractional.TrimerCylinderLower

/-! A local Poincaré estimate for the vector-valued frame on a site ball. -/

open MeasureTheory Filter Topology Real
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable (z : R3) {f : R3 → OrbitalFactorSpace} {D : ℝ}

set_option maxHeartbeats 800000 in
private lemma translated (hf : ContDiff ℝ ∞ f) (hD : 30 ≤ D) (τ : R3) (ht : ‖τ‖ < D/3) :
    (∫ x in Metric.ball z 1, ‖f (x + τ) - f x‖ ^ 2) ≤
      3*D^2 * ∑ i, ∫ x in Metric.ball z (2*D/5), ‖partialDeriv i f x‖ ^ 2 := by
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
      have := hf.continuous_fderiv (by simp)
      fun_prop
    have h8 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (x + s • τ))
        (fderiv ℝ f (x + s • τ) τ) s := fun s _ => by
      have h9 : HasDerivAt (fun s : ℝ => x + s • τ) τ s := by
        simpa using ((hasDerivAt_id s).smul_const τ).const_add x
      exact (hf.differentiable (by simp) (x + s • τ)).hasFDerivAt.comp_hasDerivAt s h9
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
  let d (i : Fin 3) := (Metric.ball z (2*D/5)).indicator (partialDeriv i f)
  have hd i : MemLp (d i) 2 volume := by
    apply (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
    have h := (contDiff_partialDeriv hf i).continuous
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
      (((h.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall)
  let A (i : Fin 3) := translationAverage ζ (fun s : ℝ => s • τ) (d i)
  have h8 (i : Fin 3) : MemLp (A i) 2 volume ∧
      (∫ x, ‖A i x‖ ^ 2) ≤ ∫ x, ‖d i x‖ ^ 2 := by
    have := memLp_translationAverage hJ hζi (hd i)
    rwa [h6, one_pow, one_mul] at this
  have h9 : ∀ x ∈ Metric.ball z 1, f (x + τ) - f x = ∑ i, τ i • A i x := by
    intro x hx
    have hc : ∀ i, Integrable fun s : ℝ => ζ s • partialDeriv i f (x + s • τ) := fun i => by
      have h10 : (fun s : ℝ => ζ s • partialDeriv i f (x + s • τ)) =
          (Set.Icc (0 : ℝ) 1).indicator fun s => partialDeriv i f (x + s • τ) := by
        ext1 s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
        · simp only [hζ, Set.indicator_of_mem hs, Pi.one_apply, one_smul]
        · simp only [hζ, Set.indicator_of_notMem hs, zero_smul]
      rw [h10]
      have := (contDiff_partialDeriv hf i).continuous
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
    · have hx' : x + t • τ ∈ Metric.ball z (2*D/5) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
        have h1 : ‖t • τ‖ ≤ ‖τ‖ := by
          rw [norm_smul,Real.norm_of_nonneg h.1]
          exact mul_le_of_le_one_left (norm_nonneg _) h.2
        rw [Metric.mem_ball,dist_eq_norm] at hx
        exact (norm_add_le _ _).trans_lt (by linarith)
      simp [d,hx']
    · simp [hζ,h]
  have hA i := (h8 i).1.const_smul (τ i)
  rw [setIntegral_congr_fun measurableSet_ball (fun x hx => congrArg (fun y : OrbitalFactorSpace => ‖y‖^2) (h9 x hx))]
  refine (setIntegral_le_integral (memLp_finsetSum Finset.univ (fun i _ => hA i)
    |>.integrable_norm_pow two_ne_zero) (ae_of_all _ (fun _ => sq_nonneg _))).trans ?_
  refine (integral_sq_norm_sum_le hA).trans ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, mul_assoc, Finset.mul_sum _ _ (D^2 : ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [integral_const_mul]
  have hi : ‖τ i‖ ≤ ‖τ‖ := PiLp.norm_apply_le τ i
  rw [Real.norm_eq_abs] at hi
  have hi' : τ i ^ 2 ≤ D^2 := by nlinarith [sq_abs (τ i),abs_nonneg (τ i)]
  have hi'' := (h8 i).2
  have he : (∫ x, ‖d i x‖ ^ 2) = ∫ x in Metric.ball z (2*D/5), ‖partialDeriv i f x‖ ^ 2 := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases h : x ∈ Metric.ball z (2*D/5) <;> simp [d,h])
  rw [he] at hi''
  exact mul_le_mul hi' hi'' (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)


private lemma ball_volume {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball z r) = π * 4/3 * r^3 := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

set_option maxHeartbeats 600000 in
theorem exists_site_anchor (hf : ContDiff ℝ ∞ f) (hD : 30 ≤ D) {E : ℝ} (he : 0 < E)
    (hg : (∑ i, ∫ x in Metric.ball z (2*D/5), ‖partialDeriv i f x‖ ^ 2) ≤ E)
    {W : R3 → OrbitalFactorSpace} (hu : ∀ᵐ x, ‖W x‖ = 1)
    (hi : IntegrableOn (fun x => ‖f x - W x‖ ^ 2) (Metric.ball z 1))
    (hw : (∫ x in Metric.ball z 1, ‖f x - W x‖ ^ 2) ≤ E) :
    ∃ v : OrbitalFactorSpace, ‖v‖ = 1 ∧
      (∫ x in Metric.ball z (3*D/10), ‖f x - v‖ ^ 2) ≤ 10*D^5*E := by
  let B := Metric.ball z 1
  let T := Metric.ball (0:R3) (D/3)
  have hd : 0 < D := by linarith
  have : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hprod : Integrable (fun p : R3 × R3 => ‖f (p.1 + p.2) - f p.1‖ ^ 2)
      ((volume.restrict B).prod (volume.restrict T)) := by
    have hc : Continuous (fun p : R3 × R3 => ‖f (p.1 + p.2) - f p.1‖ ^ 2) := by
      have := hf.continuous
      fun_prop
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))).mono_set (Set.prod_mono Metric.ball_subset_closedBall
        Metric.ball_subset_closedBall)
  by_contra! hn
  have hpt : ∀ᵐ x ∂volume.restrict B,
      10*D^5*E ≤ 2*(∫ τ in T, ‖f (x+τ) - f x‖ ^ 2) +
        2*volume.real T * ‖f x - W x‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hu] with x hx hx'
    refine (hn (W x) hx').le.trans ?_
    rw [← (measurePreserving_add_left volume x).setIntegral_preimage_emb
      (Homeomorph.addLeft x).measurableEmbedding]
    have hs : (fun τ => x + τ) ⁻¹' Metric.ball z (3*D/10) ⊆ T := by
      intro τ hτ
      have ha := dist_triangle (x+τ) z x
      rw [dist_eq_norm,add_sub_cancel_left,dist_comm z] at ha
      change dist (x+τ) z < 3*D/10 at hτ
      change dist x z < 1 at hx
      rw [Metric.mem_ball,dist_zero_right]
      exact ha.trans_lt (by linarith)
    have hI (v : OrbitalFactorSpace) : IntegrableOn (fun τ => ‖f (x+τ)-v‖^2) T :=
      (((show Continuous (fun τ => ‖f (x+τ)-v‖^2) by
        have := hf.continuous;fun_prop).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _))).mono_set Metric.ball_subset_closedBall
    apply (setIntegral_mono_set (hI (W x)) (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ => @hs _)).trans
    have hb := (integrable_const (μ := volume.restrict T) (2*‖f x-W x‖^2))
    apply (integral_mono (hI (W x)) (((hI (f x)).const_mul 2).add hb)
      (fun τ => show ‖f (x+τ)-W x‖^2 ≤ 2*‖f (x+τ)-f x‖^2 + 2*‖f x-W x‖^2 from by
        nlinarith [norm_sub_le_norm_sub_add_norm_sub (f (x+τ)) (f x) (W x),
          norm_nonneg (f (x+τ)-W x),sq_nonneg (‖f (x+τ)-f x‖ - ‖f x-W x‖)])).trans
    simp only [Pi.add_apply]
    rw [integral_add ((hI (f x)).const_mul 2) hb,integral_const_mul,setIntegral_const,smul_eq_mul]
    exact le_of_eq (by ring)
  have htot := integral_mono_ae (integrable_const _)
    ((hprod.integral_prod_left.const_mul 2).add (hi.const_mul (2*volume.real T))) hpt
  simp only [Pi.add_apply] at htot
  rw [integral_add (hprod.integral_prod_left.const_mul 2) (hi.const_mul _),
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,
    integral_integral_swap (f := fun x τ => ‖f (x+τ)-f x‖^2) hprod] at htot
  have hub : (∫ τ in T, ∫ x in B, ‖f (x+τ)-f x‖^2) ≤ volume.real T * (3*D^2*E) := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine integral_mono_ae hprod.integral_prod_right (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with τ hτ
    exact (translated z hf hD τ (by simpa [T,Metric.mem_ball] using hτ)).trans
      (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [integral_const_mul (2*volume.real T)] at htot
  have hfinal := htot.trans (add_le_add (mul_le_mul_of_nonneg_left hub (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*volume.real T)))
  unfold B T at hfinal
  rw [ball_volume _ (by norm_num),ball_volume _ (by positivity)] at hfinal
  have hsmall : π * D^3 * E ≤ π * D^5 * E := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ D) (by decide : 3 ≤ 5)) pi_pos.le) he.le
  linarith only [hfinal,hsmall,show 0 < π*D^5*E by positivity]

end MolecularGround.Fractional.Trimer
