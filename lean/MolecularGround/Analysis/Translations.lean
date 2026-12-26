module

public import MolecularGround.Analysis.TraceBound

/-!
# Averages over translations

For a weight `ζ` on a space of parameters `z` and displacements `J z` let
`(A u)(x) = ∫ ζ(z) u(x + J z) dz`. Then `‖A u‖ ≤ ‖ζ‖₁ ‖u‖` in `L²` (`memLp_translationAverage`). If
`u` is in `H¹` and the integral of `ζ` is one, then `A u` is near `u` if the derivatives of `u`
along the displacements are small (`HasH1Gradient.integral_sq_average_sub_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

section CauchySchwarz

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The square of a weighted average. -/
lemma sq_norm_integral_smul_le {ζ : α → ℝ} {v : α → F} (hζ : Integrable ζ μ)
    (hv : AEStronglyMeasurable v μ) (h : Integrable (fun z => |ζ z| * ‖v z‖ ^ 2) μ) :
    Integrable (fun z => ζ z • v z) μ ∧
      ‖∫ z, ζ z • v z ∂μ‖ ^ 2 ≤ (∫ z, |ζ z| ∂μ) * ∫ z, |ζ z| * ‖v z‖ ^ 2 ∂μ := by
  have h0 : Integrable (fun z => |ζ z| * ‖v z‖) μ := by
    refine (hζ.abs.add h).mono' (hζ.abs.aestronglyMeasurable.mul hv.norm) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change _ ≤ |ζ z| + |ζ z| * ‖v z‖ ^ 2
    nlinarith [mul_nonneg (abs_nonneg (ζ z)) (sq_nonneg (‖v z‖ - 1)), abs_nonneg (ζ z),
      mul_nonneg (abs_nonneg (ζ z)) (sq_nonneg ‖v z‖)]
  refine ⟨h0.mono (hζ.aestronglyMeasurable.smul hv) (ae_of_all _ fun z => ?_), ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖∫ z, ζ z • v z ∂μ‖ ≤ ∫ z, |ζ z| * ‖v z‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_smul, Real.norm_eq_abs]
  have h2 : discrim (∫ z, |ζ z| ∂μ) (-(2 * ∫ z, |ζ z| * ‖v z‖ ∂μ)) (∫ z, |ζ z| * ‖v z‖ ^ 2 ∂μ)
      ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have h3 : 0 ≤ ∫ z, (t * t * |ζ z| + -(2 * t) * (|ζ z| * ‖v z‖) + |ζ z| * ‖v z‖ ^ 2) ∂μ := by
      refine integral_nonneg fun z => ?_
      change 0 ≤ t * t * |ζ z| + -(2 * t) * (|ζ z| * ‖v z‖) + |ζ z| * ‖v z‖ ^ 2
      nlinarith [mul_nonneg (abs_nonneg (ζ z)) (sq_nonneg (‖v z‖ - t))]
    have h4 := integral_add ((hζ.abs.const_mul (t * t)).add (h0.const_mul (-(2 * t)))) h
    have h5 := integral_add (hζ.abs.const_mul (t * t)) (h0.const_mul (-(2 * t)))
    rw [integral_const_mul, integral_const_mul] at h5
    have h6 := h3.trans (le_of_eq (h4.trans (congrArg (· + _) h5)))
    linarith
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [discrim] at h2
  nlinarith

end CauchySchwarz

section Average

variable {ι F H : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasureSpace H] [SFinite (volume : Measure H)]

/-- The average of `u` over the displacements `J z` with the weight `ζ`. -/
noncomputable def translationAverage (ζ : H → ℝ) (J : H → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  ∫ z, ζ z • u (x + J z)

variable {ζ : H → ℝ} {J : H → EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι → F}

/-- The map `(z, x) ↦ (z, x + J z)` preserves the measure. -/
lemma measurePreserving_shear (hJ : Measurable J) :
    MeasurePreserving (fun p : H × EuclideanSpace ℝ ι => (p.1, p.2 + J p.1)) := by
  refine (MeasurePreserving.id volume).skew_product (g := fun z x => x + J z)
    (measurable_snd.add (hJ.comp measurable_fst)) (ae_of_all _ fun z => ?_)
  exact (measurePreserving_add_right volume (J z)).map_eq

omit [InnerProductSpace ℝ F] in
lemma aestronglyMeasurable_shear (hJ : Measurable J) (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (fun p : H × EuclideanSpace ℝ ι => u (p.2 + J p.1))
      (volume.prod volume) :=
  hu.comp_snd.comp_measurePreserving (measurePreserving_shear hJ)

omit [InnerProductSpace ℝ F] in
lemma integrable_shear (hJ : Measurable J) (hζ : Integrable ζ) (hu : MemLp u 2 volume) :
    Integrable (fun p : H × EuclideanSpace ℝ ι => |ζ p.1| * ‖u (p.2 + J p.1)‖ ^ 2)
      (volume.prod volume) ∧
    ∫ p : H × EuclideanSpace ℝ ι, |ζ p.1| * ‖u (p.2 + J p.1)‖ ^ 2 ∂(volume.prod volume) =
      (∫ z, |ζ z|) * ∫ x, ‖u x‖ ^ 2 := by
  have h1 := hζ.abs.mul_prod (hu.integrable_norm_pow two_ne_zero)
  have h2 := measurePreserving_shear (H := H) hJ
  refine ⟨h2.integrable_comp_of_integrable h1, ?_⟩
  rw [← integral_prod_mul]
  have h3 := integral_map h2.aemeasurable (f := fun p : H × EuclideanSpace ℝ ι =>
    |ζ p.1| * ‖u p.2‖ ^ 2) (by rw [h2.map_eq]; exact h1.aestronglyMeasurable)
  rw [h2.map_eq] at h3
  exact h3.symm

/-- For almost every `x` the average is an integral of an integrable function. -/
lemma ae_integrable_translationAverage (hJ : Measurable J) (hζ : Integrable ζ)
    (hu : MemLp u 2 volume) : ∀ᵐ x, Integrable fun z => ζ z • u (x + J z) := by
  filter_upwards [(integrable_shear hJ hζ hu).1.prod_left_ae,
    (aestronglyMeasurable_shear hJ hu.aestronglyMeasurable (H := H)).prodMk_right] with x hx hx'
  exact (sq_norm_integral_smul_le hζ hx' hx).1

/-- **Averages are bounded in `L²`.** -/
lemma memLp_translationAverage (hJ : Measurable J) (hζ : Integrable ζ) (hu : MemLp u 2 volume) :
    MemLp (translationAverage ζ J u) 2 volume ∧
      ∫ x, ‖translationAverage ζ J u x‖ ^ 2 ≤ (∫ z, |ζ z|) ^ 2 * ∫ x, ‖u x‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := integrable_shear hJ hζ hu
  have hm := aestronglyMeasurable_shear hJ hu.aestronglyMeasurable (H := H)
  have h3 : ∀ᵐ x, ‖translationAverage ζ J u x‖ ^ 2 ≤
      (∫ z, |ζ z|) * ∫ z, |ζ z| * ‖u (x + J z)‖ ^ 2 := by
    filter_upwards [h1.prod_left_ae, hm.prodMk_right] with x hx hx'
    exact (sq_norm_integral_smul_le hζ hx' hx).2
  have h4 : AEStronglyMeasurable (translationAverage ζ J u) volume :=
    ((hζ.aestronglyMeasurable.comp_fst.smul hm).prod_swap).integral_prod_right'
  have h5 : Integrable fun x => (∫ z, |ζ z|) * ∫ z, |ζ z| * ‖u (x + J z)‖ ^ 2 :=
    h1.integral_prod_right.const_mul _
  have h6 : Integrable fun x => ‖translationAverage ζ J u x‖ ^ 2 :=
    h5.mono' (h4.norm.pow 2) (h3.mono fun x hx => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm h4).2 h6, (integral_mono_ae h6 h5 h3).trans ?_⟩
  rw [integral_const_mul, ← integral_prod_symm _ h1, h2]
  exact le_of_eq (by ring)

end Average

namespace L2Limit

variable {α F : Type*} [MeasureSpace α] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set α}
  {u : ℕ → α → F} {f : α → F}

omit [InnerProductSpace ℝ F] in
lemma mono_univ (h : L2Limit K u f) : L2Limit Set.univ u f :=
  ⟨h.memLp, h.memLp_limit, h.tendsto, fun _ x hx => (hx (Set.mem_univ x)).elim,
    ae_of_all _ fun x hx => (hx (Set.mem_univ x)).elim⟩

lemma tendsto_integral_sq (h : L2Limit K u f) :
    Tendsto (fun k => ∫ x, ‖u k x‖ ^ 2) atTop (𝓝 (∫ x, ‖f x‖ ^ 2)) := by
  simpa only [real_inner_self_eq_norm_sq] using h.integral_inner h

lemma tendsto_integral_sq_sub (h : L2Limit K u f) :
    Tendsto (fun k => ∫ x, ‖u k x - f x‖ ^ 2) atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.tendsto
  have h2 := h1.pow 2
  simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  exact h2.congr fun k => toReal_eLpNorm_sq ((h.memLp k).sub h.memLp_limit)

lemma of_integral_sq_sub (hu : ∀ k, MemLp (u k) 2 volume) (hf : MemLp f 2 volume)
    (h : Tendsto (fun k => ∫ x, ‖u k x - f x‖ ^ 2) atTop (𝓝 0)) : L2Limit Set.univ u f := by
  refine ⟨hu, hf, ?_, fun _ x hx => (hx (Set.mem_univ x)).elim,
    ae_of_all _ fun x hx => (hx (Set.mem_univ x)).elim⟩
  have h1 : ∀ k, (eLpNorm (u k - f) 2 volume).toReal = √(∫ x, ‖u k x - f x‖ ^ 2) := fun k => by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, toReal_eLpNorm_sq ((hu k).sub hf)]
    rfl
  refine (ENNReal.tendsto_toReal_zero_iff fun k => ((hu k).sub hf).eLpNorm_ne_top).1 ?_
  simp only [h1]
  simpa using h.sqrt

/-- Averages respect limits in `L²`. -/
lemma translationAverage {ι H : Type*} [Fintype ι] [MeasureSpace H] [SFinite (volume : Measure H)]
    {u : ℕ → EuclideanSpace ℝ ι → F} {f : EuclideanSpace ℝ ι → F} (h : L2Limit Set.univ u f)
    {J : H → EuclideanSpace ℝ ι} (hJ : Measurable J) {ζ : H → ℝ} (hζ : Integrable ζ) :
    L2Limit Set.univ (fun k => MolecularGround.translationAverage ζ J (u k))
      (MolecularGround.translationAverage ζ J f) := by
  refine of_integral_sq_sub (fun k => (memLp_translationAverage hJ hζ (h.memLp k)).1)
    (memLp_translationAverage hJ hζ h.memLp_limit).1 ?_
  have h1 := h.tendsto_integral_sq_sub.const_mul ((∫ z, |ζ z|) ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _) (fun k => ?_) h1
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (memLp_translationAverage hJ hζ ((h.memLp k).sub h.memLp_limit)).2
  filter_upwards [ae_integrable_translationAverage hJ hζ (h.memLp k),
    ae_integrable_translationAverage hJ hζ h.memLp_limit] with x hx hx'
  simp only [MolecularGround.translationAverage, Pi.sub_apply, smul_sub]
  rw [integral_sub hx hx']

end L2Limit

section Distance

variable {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]

omit [InnerProductSpace ℝ F] [CompleteSpace F] [DecidableEq ι] in
/-- The square of the norm of a finite sum. -/
lemma sq_norm_sum_le (v : ι → F) : ‖∑ i, v i‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖v i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i‖))

omit [InnerProductSpace ℝ F] [CompleteSpace F] [DecidableEq ι] in
/-- The square of the norm of a finite sum in `L²`. -/
lemma integral_sq_norm_sum_le {α : Type*} [MeasureSpace α] {v : ι → α → F}
    (hv : ∀ i, MemLp (v i) 2 volume) :
    ∫ x, ‖∑ i, v i x‖ ^ 2 ≤ Fintype.card ι * ∑ i, ∫ x, ‖v i x‖ ^ 2 := by
  have h1 : ∀ i, Integrable fun x => ‖v i x‖ ^ 2 := fun i =>
    (hv i).integrable_norm_pow two_ne_zero
  rw [← integral_finsetSum _ fun i _ => h1 i, ← integral_const_mul]
  exact integral_mono ((memLp_finsetSum _ fun i _ => hv i).integrable_norm_pow two_ne_zero)
    ((integrable_finsetSum _ fun i _ => h1 i).const_mul _) fun x => sq_norm_sum_le _

variable {ζ : EuclideanSpace ℝ κ → ℝ} (J : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)

/-- The weight in the formula for the difference of an average and the function. -/
private noncomputable def pathWeight (ζ : EuclideanSpace ℝ κ → ℝ) (i : ι)
    (p : EuclideanSpace ℝ κ × ℝ) : ℝ :=
  (ζ p.1 * J p.1 i) * (Set.Icc (0 : ℝ) 1).indicator 1 p.2

omit [Fintype ι] [DecidableEq ι] in
private lemma pathWeight_integral (hζ : IsTest ζ) (i : ι) :
    Integrable (pathWeight J ζ i) ∧ ∫ p, |pathWeight J ζ i p| = ∫ z, |ζ z * J z i| := by
  have h1 : Integrable fun z => ζ z * J z i :=
    (hζ.smooth.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hζ.compact.mul_right
  have h2 : Integrable ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine ⟨h1.mul_prod h2, ?_⟩
  simp only [pathWeight, abs_mul (_ * _)]
  rw [show (volume : Measure (EuclideanSpace ℝ κ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun z => |ζ z * J z i|) fun t => |(Set.Icc (0 : ℝ) 1).indicator 1 t|]
  have h3 : ∀ t : ℝ, |(Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t| =
      (Set.Icc (0 : ℝ) 1).indicator 1 t := fun t =>
    abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  simp [h3, integral_indicator_one]

/-- The difference of an average and the function as a sum of averages of derivatives. -/
private lemma average_sub_eq (hζ : IsTest ζ) (h1 : ∫ z, ζ z = 1) {u : EuclideanSpace ℝ ι → F}
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ ι) :
    translationAverage ζ J u x - u x =
      ∑ i, translationAverage (pathWeight J ζ i) (fun p => p.2 • J p.1) (partialDeriv i u) x := by
  have hc := hu.continuous
  have hd : ∀ i, Continuous (partialDeriv i u) := fun i => (contDiff_partialDeriv hu i).continuous
  have h2 : ∀ i, Integrable fun p : EuclideanSpace ℝ κ × ℝ =>
      pathWeight J ζ i p • partialDeriv i u (x + p.2 • J p.1) := by
    intro i
    have h3 : Continuous fun p : EuclideanSpace ℝ κ × ℝ =>
        (ζ p.1 * J p.1 i) • partialDeriv i u (x + p.2 • J p.1) :=
      ((hζ.smooth.continuous.comp continuous_fst).mul (by fun_prop)).smul
        ((hd i).comp (by fun_prop))
    have h4 := (h3.continuousOn (s := tsupport ζ ×ˢ Set.Icc (0 : ℝ) 1)).integrableOn_compact
      (μ := volume) (hζ.compact.isCompact.prod isCompact_Icc)
    refine (h4.integrable_indicator ((isClosed_tsupport ζ).measurableSet.prod
      measurableSet_Icc)).congr (ae_of_all _ fun p => ?_)
    by_cases hp1 : p.1 ∈ tsupport ζ <;> by_cases hp2 : p.2 ∈ Set.Icc (0 : ℝ) 1
    · simp only [pathWeight, Set.indicator_of_mem hp2, Pi.one_apply, mul_one]
      exact Set.indicator_of_mem (Set.mk_mem_prod hp1 hp2) _
    · simp only [pathWeight, Set.indicator_of_notMem hp2, mul_zero, zero_smul]
      exact Set.indicator_of_notMem (fun h => hp2 (Set.mem_prod.1 h).2) _
    · simp only [pathWeight, image_eq_zero_of_notMem_tsupport hp1, zero_mul, zero_smul]
      exact Set.indicator_of_notMem (fun h => hp1 (Set.mem_prod.1 h).1) _
    · simp only [pathWeight, image_eq_zero_of_notMem_tsupport hp1, zero_mul, zero_smul]
      exact Set.indicator_of_notMem (fun h => hp1 (Set.mem_prod.1 h).1) _
  have h3 : ∀ z, ζ z • (u (x + J z) - u x) = ∫ t : ℝ, ∑ i,
      pathWeight J ζ i (z, t) • partialDeriv i u (x + t • J z) := by
    intro z
    have h4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (x + t • J z))
        (∑ i, J z i • partialDeriv i u (x + t • J z)) t := by
      intro t
      rw [← fderiv_apply_eq_sum]
      have h5 := (hu.differentiable (by simp) (x + t • J z)).hasFDerivAt
      have h6 : HasDerivAt (fun t : ℝ => x + t • J z) (J z) t := by
        simpa using ((hasDerivAt_id t).smul_const (J z)).const_add x
      exact h5.comp_hasDerivAt t h6
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => h4 t) (Continuous.intervalIntegrable (continuous_finsetSum _ fun i _ =>
        ((hd i).comp (by fun_prop)).const_smul _) _ _)
    simp only [one_smul, zero_smul, add_zero] at h5
    rw [← h5, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [pathWeight, Set.indicator_of_mem ht, Pi.one_apply, mul_one, Finset.smul_sum,
        smul_smul]
    · simp only [pathWeight, Set.indicator_of_notMem ht, mul_zero, zero_smul, smul_zero,
        Finset.sum_const_zero]
  have h4 : Integrable fun z => ζ z • u (x + J z) :=
    (hζ.smooth.continuous.smul (hc.comp (by fun_prop))).integrable_of_hasCompactSupport
      hζ.compact.smul_right
  have h5 : Integrable ζ := hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact
  have h6 : translationAverage ζ J u x - u x = ∫ z, ζ z • (u (x + J z) - u x) := by
    simp only [smul_sub]
    rw [integral_sub h4 (h5.smul_const _), integral_smul_const, h1, one_smul]
    rfl
  rw [h6, integral_congr_ae (ae_of_all _ h3)]
  simp only [translationAverage]
  rw [← integral_finsetSum _ fun i _ => h2 i]
  exact (integral_prod _ (integrable_finsetSum _ fun i _ => h2 i)).symm

/-- **An average is near the function if the derivatives along the displacements are small.** -/
theorem HasH1Gradient.integral_sq_average_sub_le {f : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F} (h : HasH1Gradient f g) (hζ : IsTest ζ)
    (h1 : ∫ z, ζ z = 1) :
    ∫ x, ‖translationAverage ζ J f x - f x‖ ^ 2 ≤
      Fintype.card ι * ∑ i, (∫ z, |ζ z * J z i|) ^ 2 * ∫ x, ‖g i x‖ ^ 2 := by
  obtain ⟨u, hu, h2, h3, -⟩ := h.exists_smoothing
  have hJ : Measurable J := J.continuous.measurable
  have hJ' : Measurable fun p : EuclideanSpace ℝ κ × ℝ => p.2 • J p.1 := by fun_prop
  have hζ' : Integrable ζ := hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact
  have h4 : ∀ k, ∫ x, ‖translationAverage ζ J (u k) x - u k x‖ ^ 2 ≤
      Fintype.card ι * ∑ i, (∫ z, |ζ z * J z i|) ^ 2 * ∫ x, ‖partialDeriv i (u k) x‖ ^ 2 := by
    intro k
    simp only [average_sub_eq J hζ h1 (hu k)]
    refine (integral_sq_norm_sum_le fun i => (memLp_translationAverage hJ'
      (pathWeight_integral J hζ i).1 ((h3 i).memLp k)).1).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    refine (memLp_translationAverage hJ' (pathWeight_integral J hζ i).1 ((h3 i).memLp k)).2.trans ?_
    rw [(pathWeight_integral J hζ i).2]
  have h5 := (h2.mono_univ.translationAverage hJ hζ').add
    (h2.mono_univ.smul (a := fun _ => -1) aestronglyMeasurable_const (C := 1) (by simp))
  have h6 := h5.tendsto_integral_sq
  have h7 : Tendsto (fun k => (Fintype.card ι : ℝ) * ∑ i, (∫ z, |ζ z * J z i|) ^ 2 *
      ∫ x, ‖partialDeriv i (u k) x‖ ^ 2) atTop (𝓝 (Fintype.card ι * ∑ i, (∫ z, |ζ z * J z i|) ^ 2 *
        ∫ x, ‖g i x‖ ^ 2)) :=
    (tendsto_finsetSum _ fun i _ => (h3 i).tendsto_integral_sq.const_mul _).const_mul _
  refine le_of_tendsto_of_tendsto' (by simpa [sub_eq_add_neg] using h6) h7 fun k => ?_
  simpa [sub_eq_add_neg] using h4 k

end Distance

end MolecularGround
