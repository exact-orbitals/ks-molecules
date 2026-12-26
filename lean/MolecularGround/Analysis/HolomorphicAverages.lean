module

public import MolecularGround.Analysis.L2Limit

/-!
# Holomorphic averages with a factor that depends on the parameter

Let `F κ` be functions on a compact set whose averages against fixed functions are holomorphic in
`κ`, with norms in `L²` that are locally bounded. Then the averages of `B κ · F κ` are holomorphic
for every continuous factor `B` that is holomorphic in `κ` (`differentiableOn_average_mul`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

section Partition

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A compact set has a simple function into itself that moves its points by less than `δ`. -/
lemma exists_simpleFunc_near {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) {δ : ℝ≥0∞}
    (hδ : 0 < δ) : ∃ s : SimpleFunc X X, (∀ x, s x ∈ K) ∧ ∀ x ∈ K, edist (s x) x < δ := by
  obtain ⟨t, ht, htf, hcov⟩ := EMetric.totallyBounded_iff'.1 hK.totallyBounded δ hδ
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨y, hy⟩
  obtain ⟨e, rfl⟩ := htf.countable.exists_eq_range htne
  choose! k hk using fun y (hy : y ∈ range e) => hy
  obtain ⟨N, hN⟩ := (htf.image k).bddAbove
  refine ⟨SimpleFunc.nearestPt e N, fun x => ht ?_, fun x hx => ?_⟩
  · exact mem_range_self _
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    refine (SimpleFunc.edist_nearestPt_le e x (hN (mem_image_of_mem k hy))).trans_lt ?_
    rw [hk y hy, edist_comm]
    exact hxy

end Partition

section Pairing

variable {X : Type*} [MeasureSpace X] {μ : Measure X} {K : Set X} {b : X → ℂ}

/-- The pairing in `L²`. -/
lemma norm_integral_mul_le {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h1 : eLpNorm (fun x => f x * g x) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ :=
    eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hf.aestronglyMeasurable
      hg.aestronglyMeasurable
  refine (norm_integral_le_lintegral_norm _).trans ?_
  rw [← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne hg.ne) ?_
  refine (le_of_eq ?_).trans h1
  rw [show (fun x => f x * g x) = f * g from rfl,
    eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  simp [ofReal_norm]

/-- An average is bounded by the norm in `L²` over the support of the factor. -/
lemma norm_average_le {f : X → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : eLpNorm f 2 (μ.restrict K) ≤ ENNReal.ofReal M) (hb : MemLp b 2 μ)
    (hbK : Function.support b ⊆ K) (hb1 : eLpNorm b 2 μ ≤ 1) : ‖∫ x, b x * f x ∂μ‖ ≤ M := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by
    rw [show b x = 0 from Function.notMem_support.1 fun h1 => hx (hbK h1), zero_mul]]
  refine (norm_integral_mul_le (hb.restrict K) (hf.trans_lt ENNReal.ofReal_lt_top)).trans ?_
  have h1 : (eLpNorm b 2 (μ.restrict K)).toReal ≤ 1 := by
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hb1
  calc _ ≤ 1 * M := by
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal hM hf
    _ = M := one_mul M

/-- A norm in `L²` over a set is bounded by the averages against functions on this set. -/
lemma eLpNorm_le_of_average_le {f : X → ℂ} {M : ℝ} (hK : MeasurableSet K)
    (hf : MemLp f 2 (μ.restrict K))
    (h : ∀ b : X → ℂ, MemLp b 2 μ → Function.support b ⊆ K → eLpNorm b 2 μ ≤ 1 →
      ‖∫ x, b x * f x ∂μ‖ ≤ M) : eLpNorm f 2 (μ.restrict K) ≤ ENNReal.ofReal M := by
  set N := (eLpNorm f 2 (μ.restrict K)).toReal with hN
  have hNe : eLpNorm f 2 (μ.restrict K) = ENNReal.ofReal N := (ENNReal.ofReal_toReal hf.ne).symm
  rw [hNe]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (ENNReal.toReal_nonneg : 0 ≤ N).eq_or_lt with h0 | h0
  · refine h0.symm.trans_le ?_
    exact (norm_nonneg _).trans (h 0 MemLp.zero (by simp) (by simp))
  have hb1 : MemLp (fun x => ((N⁻¹ : ℝ) : ℂ) * star (f x)) 2 (μ.restrict K) :=
    hf.star.const_mul _
  have hb2 : eLpNorm (fun x => ((N⁻¹ : ℝ) : ℂ) * star (f x)) 2 (μ.restrict K) ≤ 1 := by
    have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := N⁻¹) (g := f) hb1.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real, norm_star, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]) 2
    rw [hNe, ← ENNReal.ofReal_mul (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne',
      ENNReal.ofReal_one] at h1
    exact h1
  have h2 := h (K.indicator fun x => ((N⁻¹ : ℝ) : ℂ) * star (f x))
    ((memLp_indicator_iff_restrict hK.nullMeasurableSet).2 hb1) (support_indicator_subset)
    (by rwa [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet])
  have h3 : ∫ x, K.indicator (fun x => ((N⁻¹ : ℝ) : ℂ) * star (f x)) x * f x ∂μ = (N : ℂ) := by
    have h4 : (fun x => K.indicator (fun x => ((N⁻¹ : ℝ) : ℂ) * star (f x)) x * f x) =
        K.indicator fun x => ((N⁻¹ * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      by_cases hx : x ∈ K
      · simp only [indicator_of_mem hx]
        push_cast
        rw [mul_assoc, Complex.star_def, Complex.conj_mul']
      · simp [indicator_of_notMem hx]
    rw [h4, integral_indicator hK, integral_complex_ofReal, integral_const_mul,
      ← toReal_eLpNorm_sq hf, ← hN]
    congr 1
    field_simp
  rw [h3, Complex.norm_real, Real.norm_of_nonneg h0.le] at h2
  exact h2

end Pairing

variable {X : Type*} [PseudoEMetricSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {K : Set X} {O : Set ℂ} {F B : ℂ → X → ℂ} {b : X → ℂ}

/-- **A factor that depends on the parameter.** If the averages of `F κ` against functions on the
compact set `K` are holomorphic in `κ`, then so are the averages of `B κ · F κ`. -/
theorem differentiableOn_average_mul (hK : IsCompact K) (hKm : MeasurableSet K) (hO : IsOpen O)
    (hFb : ∀ κ ∈ O, ∃ M : ℝ, ∀ᶠ κ' in 𝓝 κ, eLpNorm (F κ') 2 (μ.restrict K) ≤ ENNReal.ofReal M)
    (hFd : ∀ b : X → ℂ, MemLp b 2 μ → Function.support b ⊆ K →
      DifferentiableOn ℂ (fun κ => ∫ x, b x * F κ x ∂μ) O)
    (hB : ContinuousOn (fun p : ℂ × X => B p.1 p.2) (O ×ˢ K))
    (hBd : ∀ x ∈ K, DifferentiableOn ℂ (fun κ => B κ x) O)
    (hb : MemLp b 2 μ) (hbK : Function.support b ⊆ K) :
    DifferentiableOn ℂ (fun κ => ∫ x, b x * (B κ x * F κ x) ∂μ) O := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have h0 : b = 0 := Function.support_eq_empty_iff.1 (subset_empty_iff.1 hbK)
    simp [h0]
  intro κ₀ hκ₀
  -- A closed ball in `O` with one bound for the norms.
  obtain ⟨M, hM⟩ := hFb κ₀ hκ₀
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (hM.and (hO.mem_nhds hκ₀))
  have hr2 : Metric.closedBall κ₀ (r / 2) ⊆ Metric.ball κ₀ r :=
    Metric.closedBall_subset_ball (by linarith)
  have huc : UniformContinuousOn (fun p : ℂ × X => B p.1 p.2)
      (Metric.closedBall κ₀ (r / 2) ×ˢ K) :=
    ((isCompact_closedBall _ _).prod hK).uniformContinuousOn_of_continuous
      (hB.mono (prod_mono (fun κ hκ => (hrb κ (hr2 hκ)).2) subset_rfl))
  -- Simple functions near the identity.
  have hs : ∀ k : ℕ, ∃ s : SimpleFunc X X, (∀ x, s x ∈ K) ∧
      ∀ κ ∈ Metric.closedBall κ₀ (r / 2), ∀ x ∈ K, ‖B κ x - B κ (s x)‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hδ2⟩ := EMetric.uniformContinuousOn_iff.1 huc (ENNReal.ofReal _)
      (ENNReal.ofReal_pos.2 hk)
    obtain ⟨s, hs1, hs2⟩ := exists_simpleFunc_near hK hne hδ
    refine ⟨s, hs1, fun κ hκ x hx => ?_⟩
    have h1 := hδ2 (a := (κ, x)) ⟨hκ, hx⟩ (b := (κ, s x)) ⟨hκ, hs1 x⟩ (by
      rw [Prod.edist_eq, max_lt_iff, edist_self, edist_comm]
      exact ⟨hδ, hs2 x hx⟩)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hk, dist_eq_norm] at h1
    exact h1.le
  choose s hs1 hs2 using hs
  have hset : ∀ h : X → ℂ, ∫ x, b x * h x ∂μ = ∫ x in K, b x * h x ∂μ := fun h =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [show b x = 0 from Function.notMem_support.1 fun h1 => hx (hbK h1), zero_mul]).symm
  have hFK : ∀ κ ∈ Metric.closedBall κ₀ (r / 2), MemLp (F κ) 2 (μ.restrict K) := fun κ hκ =>
    (hrb κ (hr2 hκ)).1.trans_lt ENNReal.ofReal_lt_top
  have hBm : ∀ κ ∈ Metric.closedBall κ₀ (r / 2),
      AEStronglyMeasurable (fun x => B κ x) (μ.restrict K) := fun κ hκ =>
    ContinuousOn.aestronglyMeasurable_of_isCompact (hB.comp (f := fun x => (κ, x))
      (by fun_prop) fun x hx => ⟨(hrb κ (hr2 hκ)).2, hx⟩) hK hKm
  set G : ℕ → ℂ → ℂ := fun k κ => ∫ x, b x * (B κ (s k x) * F κ x) ∂μ with hG
  have hGd : ∀ k, DifferentiableOn ℂ (G k) (Metric.ball κ₀ (r / 2)) := by
    intro k
    have h1 : ∀ κ ∈ Metric.ball κ₀ (r / 2), G k κ =
        ∑ y ∈ (s k).range, B κ y * ∫ x, (s k ⁻¹' {y}).indicator b x * F κ x ∂μ := by
      intro κ hκ
      have h2 : ∀ y ∈ (s k).range,
          Integrable (fun x => B κ y * ((s k ⁻¹' {y}).indicator b x * F κ x)) (μ.restrict K) :=
        fun y _ => (MemLp.integrable_mul ((hb.indicator
          ((s k).measurableSet_fiber y).nullMeasurableSet).restrict K)
          (hFK κ (Metric.ball_subset_closedBall hκ))).const_mul _
      have h3 : ∀ y, ∫ x, (s k ⁻¹' {y}).indicator b x * F κ x ∂μ =
          ∫ x in K, (s k ⁻¹' {y}).indicator b x * F κ x ∂μ := fun y =>
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          have h4 : b x = 0 := Function.notMem_support.1 fun h1 => hx (hbK h1)
          simp [indicator_apply, h4]).symm
      simp only [hG]
      rw [hset]
      simp only [h3, ← integral_const_mul]
      rw [← integral_finsetSum _ h2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [Finset.sum_eq_single (s k x)]
      · simp only [indicator_apply, mem_preimage, mem_singleton_iff, ite_true]
        ring
      · intro y _ hy
        simp [hy.symm]
      · intro h
        exact absurd ((s k).mem_range_self x) h
    refine DifferentiableOn.congr (DifferentiableOn.fun_sum fun y hy => ?_) h1
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hy
    have hsub : Metric.ball κ₀ (r / 2) ⊆ O := fun κ hκ =>
      (hrb κ (hr2 (Metric.ball_subset_closedBall hκ))).2
    refine ((hBd _ (hs1 k x)).mono hsub).mul ((hFd _ (hb.indicator
      ((s k).measurableSet_fiber _).nullMeasurableSet) ?_).mono hsub)
    refine fun x hx => hbK fun h => hx ?_
    simp [indicator_apply, h]
  have hGu : TendstoUniformlyOn G (fun κ => ∫ x, b x * (B κ x * F κ x) ∂μ) atTop
      (Metric.ball κ₀ (r / 2)) := by
    have hle : ∀ k, ∀ κ ∈ Metric.ball κ₀ (r / 2), dist (∫ x, b x * (B κ x * F κ x) ∂μ) (G k κ) ≤
        1 / ((k : ℝ) + 1) * ((eLpNorm b 2 μ).toReal * (ENNReal.ofReal M).toReal) := by
      intro k κ hκ
      have hκ' := Metric.ball_subset_closedBall hκ
      have hbK' : MemLp b 2 (μ.restrict K) := hb.restrict K
      obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hB.comp (f := fun x => (κ, x))
        (by fun_prop) fun x hx => ⟨(hrb κ (hr2 hκ')).2, hx⟩)
      have h1 : MemLp (fun x => b x * B κ x) 2 (μ.restrict K) := by
        refine MemLp.of_le_mul (c := A) hbK' (hbK'.aestronglyMeasurable.mul (hBm κ hκ')) ?_
        filter_upwards [ae_restrict_mem hKm] with x hx
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hA x hx) (norm_nonneg _)
      have hm : AEStronglyMeasurable (fun x => b x * (B κ x - B κ (s k x))) (μ.restrict K) :=
        hbK'.aestronglyMeasurable.mul ((hBm κ hκ').sub
          ((s k).map (B κ)).stronglyMeasurable.aestronglyMeasurable)
      have h2 : ∀ᵐ x ∂(μ.restrict K), ‖b x * (B κ x - B κ (s k x))‖ ≤
          1 / ((k : ℝ) + 1) * ‖b x‖ := by
        filter_upwards [ae_restrict_mem hKm] with x hx
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hs2 k κ hκ' x hx) (norm_nonneg _)
      have h3 : MemLp (fun x => b x * (B κ x - B κ (s k x))) 2 (μ.restrict K) :=
        MemLp.of_le_mul hbK' hm h2
      have h4 : (∫ x, b x * (B κ x * F κ x) ∂μ) - G k κ =
          ∫ x in K, (b x * (B κ x - B κ (s k x))) * F κ x ∂μ := by
        simp only [hG]
        rw [hset, hset, ← integral_sub]
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          beta_reduce
          ring
        · refine (h1.integrable_mul (hFK κ hκ')).congr (Eventually.of_forall fun x => ?_)
          simp only [Pi.mul_apply]
          ring
        · refine ((h1.sub h3).integrable_mul (hFK κ hκ')).congr (Eventually.of_forall fun x => ?_)
          simp only [Pi.mul_apply, Pi.sub_apply]
          ring
      rw [dist_eq_norm, h4]
      refine (norm_integral_mul_le h3 (hFK κ hκ')).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul ?_ (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrb κ (hr2 hκ')).1)
        ENNReal.toReal_nonneg (by positivity)
      have h5 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm h2 2
      rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)),
        ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.ne) (h5.trans ?_)
      gcongr
      exact Measure.restrict_le_self
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      ((eLpNorm b 2 μ).toReal * (ENNReal.ofReal M).toReal)
    rw [zero_mul] at h1
    filter_upwards [h1.eventually_lt_const hε] with k hk κ hκ
    exact (hle k κ hκ).trans_lt hk
  exact ((hGu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hGd)
    Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds _ (by linarith))).differentiableWithinAt

end MolecularGround
