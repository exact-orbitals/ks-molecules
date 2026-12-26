module

public import MolecularGround.Analysis.WeakLimits
public import MolecularGround.Analysis.Translations
public import MolecularGround.Analysis.LocalH1
public import MolecularGround.Recenter
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# Derivatives from difference quotients

For `f` in `H¹` the difference `f(x + t e) - f(x)` is at most `|t| ‖∂ₑ f‖` in `L²`
(`HasH1Gradient.integral_sq_sub_le`). If the gradients of the cutoffs `η (f(x + t e) - f(x))` are of
the order `t` in `L²`, then `η ∂ₑ f` is in `H¹` (`HasH1Gradient.exists_smul_gradient`). A function
whose cutoffs are in `H¹` has a weak gradient on the whole space (`exists_weakGradient_of_cutoff`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public section

namespace MolecularGround

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {f : R3 → F} {g : Fin 3 → R3 → F}

/-! ## Translations -/

lemma LocallyMemLp.translate {E : Type*} [NormedAddCommGroup E] {f : R3 → E} {p : ℝ≥0∞}
    (h : LocallyMemLp Set.univ f p) (a : R3) :
    LocallyMemLp Set.univ (fun x => f (x + a)) p := fun K _ hK => by
  have h1 : IsCompact ((· + a) '' K) := hK.image (continuous_id.add continuous_const)
  exact ((h _ (Set.subset_univ _) h1).comp_measurePreserving
    ((measurePreserving_add_right volume a).restrict_preimage h1.measurableSet)).mono_measure
      (Measure.restrict_mono (Set.subset_preimage_image _ K) le_rfl)

lemma IsLocalH1.translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E}
    {g : Fin 3 → R3 → E} (h : IsLocalH1 Set.univ f g) (a : R3) :
    IsLocalH1 Set.univ (fun x => f (x + a)) fun i x => g i (x + a) := by
  refine ⟨h.bounded.translate a, fun i => (h.gradient i).translate a, fun η hη _ i => ?_⟩
  have h1 := h.weak _ (hη.translate (-a)) (Set.subset_univ _) i
  rw [← integral_add_right_eq_self _ a,
    ← integral_add_right_eq_self (fun x => η (x + -a) • g i x) a] at h1
  simpa [partialDeriv, fderiv_comp_add_right, add_assoc] using h1

/-! ## Difference quotients -/

/-- The displacement by `t` in the direction `b`. -/
noncomputable def step (b : Fin 3) (t : ℝ) : R3 := t • EuclideanSpace.single b 1

/-- The difference of a smooth function and its translate is an average of a derivative. -/
lemma sub_eq_translationAverage {u : R3 → F} (hu : ContDiff ℝ ∞ u) (b : Fin 3) (t : ℝ) (x : R3) :
    u (x + step b t) - u x = t • translationAverage ((Set.Icc (0 : ℝ) 1).indicator 1)
      (fun s => step b (s * t)) (partialDeriv b u) x := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + step b (s * t)))
      (t • partialDeriv b u (x + step b (s * t))) s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => x + step b (s * t)) (step b t) s := by
      simpa [step] using (((hasDerivAt_id s).mul_const t).smul_const
        (EuclideanSpace.single b (1 : ℝ))).const_add x
    have h3 := (hu.differentiable (by simp) (x + step b (s * t))).hasFDerivAt.comp_hasDerivAt s h2
    rwa [show step b t = t • EuclideanSpace.single b (1 : ℝ) from rfl, map_smul] at h3
  have hc : Continuous fun s : ℝ => t • partialDeriv b u (x + step b (s * t)) := by
    have := (contDiff_partialDeriv hu b).continuous
    unfold step
    fun_prop
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
    (hc.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul] at h4
  have h5 : step b 0 = 0 := by simp [step]
  rw [h5, add_zero] at h4
  rw [← h4, translationAverage, ← integral_smul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hs, Pi.one_apply, one_smul]
  · simp only [Set.indicator_of_notMem hs, zero_smul, smul_zero]

/-- **Differences in `L²`.** -/
lemma HasH1Gradient.integral_sq_sub_le (h : HasH1Gradient f g) (b : Fin 3) (t : ℝ) :
    ∫ x, ‖f (x + step b t) - f x‖ ^ 2 ≤ t ^ 2 * ∫ x, ‖g b x‖ ^ 2 := by
  obtain ⟨u, hu, h1, h2, -⟩ := h.exists_smoothing
  have h3 : L2Limit Set.univ (fun k x => u k (x + step b t)) fun x => f (x + step b t) :=
    .of_integral_sq_sub (fun k => memLp_translate (h1.memLp k) _) (memLp_translate h.memLp _)
      (h1.tendsto_integral_sq_sub.congr fun k =>
        (integral_add_right_eq_self (fun x => ‖u k x - f x‖ ^ 2) (step b t)).symm)
  have h4 := (h3.add (h1.mono_univ.const_smul (-1))).tendsto_integral_sq
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h4
  refine le_of_tendsto_of_tendsto' h4 ((h2 b).tendsto_integral_sq.const_mul (t ^ 2)) fun k => ?_
  have hζ : Integrable ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hJ : Measurable fun s : ℝ => step b (s * t) := by unfold step; fun_prop
  have h5 := (memLp_translationAverage hJ hζ ((h2 b).memLp k)).2
  have h6 : ∫ s, |(Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s| = 1 := by
    have h7 : ∀ s, |(Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s| =
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s := fun s =>
      abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) s)
    simp [h7, integral_indicator_one measurableSet_Icc]
  rw [h6, one_pow, one_mul] at h5
  simp only [sub_eq_translationAverage (hu k), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h5 (sq_nonneg t)

/-- A test function times a component. -/
lemma LocallyMemLp.integral_mul_inner {w : R3 → F} {η : R3 → ℝ} (hw : LocallyMemLp Set.univ w 2)
    (hη : IsTest η) (q : F) : Integrable (fun x => η x * ⟪w x, q⟫_ℝ) ∧
      ∫ x, η x * ⟪w x, q⟫_ℝ = ⟪∫ x, η x • w x, q⟫_ℝ := by
  have h1 := hw.integrable_smul one_le_two hη.smooth.continuous hη.compact (Set.subset_univ _)
  have h2 := integral_inner (𝕜 := ℝ) h1 q
  have h3 := h1.inner_const (𝕜 := ℝ) q
  simp only [real_inner_comm q, real_inner_smul_right] at h2 h3 ⊢
  exact ⟨h3, h2⟩

/-- The difference quotients converge to the derivative, against a test function. -/
lemma HasWeakGradientOn.tendsto_integral_quotient (h : HasWeakGradientOn Set.univ f g)
    (hf : LocallyMemLp Set.univ f 2) (hg : ∀ i, LocallyMemLp Set.univ (g i) 2) (b : Fin 3)
    {ξ : R3 → ℝ} (hξ : IsTest ξ) (q : F) :
    Tendsto (fun t : ℝ => ∫ x, t⁻¹ * (ξ x * ⟪f (x + step b t) - f x, q⟫_ℝ)) (𝓝[>] 0)
      (𝓝 (∫ x, ξ x * ⟪g b x, q⟫_ℝ)) := by
  obtain ⟨χ, hχ, -, -, V, -, hV, hχ1⟩ := exists_cutoff_eq_one isOpen_univ
    (hξ.compact.isCompact.cthickening (r := 1)) (Set.subset_univ _)
  have i1 : ∀ {w : R3 → F} {η : R3 → ℝ}, LocallyMemLp Set.univ w 2 → IsTest η →
      Integrable (fun x => η x * ⟪w x, q⟫_ℝ) ∧
        ∫ x, η x * ⟪w x, q⟫_ℝ = ⟪∫ x, η x • w x, q⟫_ℝ := fun hw hη => hw.integral_mul_inner hη q
  obtain ⟨C, hC⟩ := hξ.smooth.lipschitzWith_of_hasCompactSupport hξ.compact (by simp)
  have h1 := hC.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (i1 hf hχ).1
    (-EuclideanSpace.single b (1 : ℝ))
  have h2 : ∀ x, χ x = 1 ∨ ξ x = 0 ∧ partialDeriv b ξ x = 0 := fun x => by
    by_cases hx : x ∈ tsupport ξ
    · exact .inl (hχ1 x (hV (Metric.self_subset_cthickening _ hx)))
    · exact .inr ⟨image_eq_zero_of_notMem_tsupport hx,
        image_eq_zero_of_notMem_tsupport fun h3 => hx (tsupport_partialDeriv ξ b h3)⟩
  have h3 : ∫ x, lineDeriv ℝ ξ x (-EuclideanSpace.single b (1 : ℝ)) * (χ x * ⟪f x, q⟫_ℝ) =
      ∫ x, ξ x * ⟪g b x, q⟫_ℝ := by
    rw [(i1 (hg b) hξ).2, ← neg_neg (∫ x, ξ x • g b x), ← h ξ hξ (Set.subset_univ _) b,
      inner_neg_left, ← (i1 hf (hξ.partialDeriv b)).2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [(hξ.smooth.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    rcases h2 x with h3 | h3
    · rw [h3, one_mul, neg_mul]; rfl
    · rw [show fderiv ℝ ξ x (EuclideanSpace.single b 1) = 0 from h3.2, h3.2]; simp
  rw [h3] at h1
  refine h1.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h4 := i1 hf (hξ.translate (-step b t))
  have h5 : ∀ x, ξ (x + step b t + -step b t) * ⟪f (x + step b t), q⟫_ℝ =
      ξ x * ⟪f (x + step b t), q⟫_ℝ := fun x => by rw [add_neg_cancel_right]
  have h6 : Integrable fun x => ξ x * ⟪f (x + step b t), q⟫_ℝ :=
    (h4.1.comp_add_right (step b t)).congr (ae_of_all _ h5)
  have h7 : ∫ x, ξ x * ⟪f (x + step b t), q⟫_ℝ = ∫ x, ξ (x + -step b t) * ⟪f x, q⟫_ℝ := by
    rw [← integral_add_right_eq_self (fun x => ξ (x + -step b t) * ⟪f x, q⟫_ℝ) (step b t)]
    exact integral_congr_ae (ae_of_all _ fun x => (h5 x).symm)
  rw [integral_const_mul]
  simp only [inner_sub_left, mul_sub]
  rw [integral_sub h6 (i1 hf hξ).1, h7, ← integral_sub h4.1 (i1 hf hξ).1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h8 : x + t • -EuclideanSpace.single b (1 : ℝ) = x + -step b t := by simp [step]
  simp only [h8, smul_eq_mul]
  by_cases hx : x ∈ Metric.cthickening 1 (tsupport ξ)
  · rw [hχ1 x (hV hx)]
    ring
  · have h9 : ξ (x + -step b t) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx
      (Metric.mem_cthickening_of_dist_le _ _ _ _ h (by
        simp [step, norm_smul, abs_of_pos ht.1, ht.2]))
    have h10 : ξ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (Metric.self_subset_cthickening _ h)
    simp [h9, h10]

/-- **A derivative from its difference quotients.** If the gradients of the cutoffs of the
differences are of the order `t` in `L²`, then the cutoff of the derivative is in `H¹`. -/
theorem HasH1Gradient.exists_smul_gradient [TopologicalSpace.SeparableSpace F]
    (h : HasH1Gradient f g) (b : Fin 3) {η : R3 → ℝ} (hη : IsTest η) {C : ℝ}
    (hC : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, ∫ x, ‖η x • (g a (x + step b t) - g a x) +
      partialDeriv a η x • (f (x + step b t) - f x)‖ ^ 2 ≤ C * t ^ 2) :
    ∃ G, HasH1Gradient (fun x => η x • g b x) G := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hpos⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually hC)
  set τ : ℕ → ℝ := fun n => 1 / (((n + N : ℕ) : ℝ) + 1) with hτ
  have hτ0 : ∀ n, 0 < τ n := fun n => hpos _
  have hτ1 : Tendsto τ atTop (𝓝[>] 0) := h1.comp (tendsto_add_atTop_nat N)
  -- the difference quotients
  have h2 : ∀ n, HasH1Gradient (fun x => η x • (f (x + step b (τ n)) - f x)) fun a x =>
      η x • (g a (x + step b (τ n)) - g a x) +
        partialDeriv a η x • (f (x + step b (τ n)) - f x) := fun n => by
    have h3 := (h.translate (step b (τ n))).sub h
    exact HasWeakGradientOn.hasH1Gradient_smul (Ω := Set.univ) (fun η hη _ => h3.weak η hη)
      (.of_memLp h3.memLp) (fun i => .of_memLp (h3.memLp_gradient i)) hη (Set.subset_univ _)
  set v : Fin 3 → ℕ → R3 → F := fun a n x => (τ n)⁻¹ • (η x • (g a (x + step b (τ n)) - g a x) +
    partialDeriv a η x • (f (x + step b (τ n)) - f x)) with hv
  have hv1 : ∀ a n, MemLp (v a n) 2 volume := fun a n => ((h2 n).memLp_gradient a).const_smul _
  obtain ⟨φ, G, hφ, hG, hw, -⟩ := exists_weakLimit (𝕜 := ℝ) hv1 (C := √C) fun a n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [toReal_eLpNorm_sq (hv1 a n)]
    simp only [hv, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (hτ0 n).le]
    rw [integral_const_mul, inv_pow, inv_mul_le_iff₀ (pow_pos (hτ0 n) 2), mul_comm]
    exact hN (n + N) (Nat.le_add_left N n) a
  have hgb : LocallyMemLp Set.univ (g b) 2 := .of_memLp (h.memLp_gradient b)
  refine ⟨G, hgb.memLp_smul hη.smooth.continuous hη.compact (Set.subset_univ _), hG,
    fun ξ hξ a => ext_inner_right ℝ fun q => ?_⟩
  have hξη : IsTest fun x => partialDeriv a ξ x * η x :=
    ⟨(hξ.partialDeriv a).smooth.mul hη.smooth, hη.compact.mul_left⟩
  have h3 := ((HasWeakGradientOn.tendsto_integral_quotient (fun η hη _ => h.weak η hη)
    (.of_memLp h.memLp) (fun i => .of_memLp (h.memLp_gradient i)) b hξη q).comp hτ1).comp
      hφ.tendsto_atTop
  have h4 := (hw a ξ q hξ.memLp).neg
  rw [(hgb.integral_mul_inner hξη q).2] at h3
  simp only [mul_smul] at h3
  refine tendsto_nhds_unique h3 ?_
  have e1 : ∀ {w : R3 → F}, MemLp w 2 volume → ∫ x, ⟪w x, ξ x • q⟫_ℝ = ⟪∫ x, ξ x • w x, q⟫_ℝ :=
    fun hw => by
      simpa only [real_inner_smul_right] using
        ((LocallyMemLp.of_memLp hw).integral_mul_inner hξ q).2
  simp only [RCLike.ofReal_real_eq_id, id, e1 (hG a), e1 (hv1 a _), ← inner_neg_left] at h4
  refine h4.congr fun k => ?_
  have h5 := (h2 (φ k)).weak ξ hξ a
  have h6 := (LocallyMemLp.of_memLp ((h.translate (step b (τ (φ k)))).sub h).memLp
    (Ω := Set.univ)).integral_mul_inner hξη q
  simp only [hv, smul_comm _ (τ (φ k))⁻¹, Function.comp_apply]
  rw [integral_smul, ← smul_neg, ← h5, integral_const_mul, h6.2, real_inner_smul_left]
  simp only [mul_smul]

/-- Weak gradients of all cutoffs fit together. -/
lemma exists_weakGradient_of_cutoff {f : R3 → F}
    (h : ∀ η : R3 → ℝ, IsTest η → (∀ x, η x ∈ Set.Icc 0 1) →
      ∃ G, HasH1Gradient (fun x => η x • f x) G) :
    ∃ G : Fin 3 → R3 → F, HasWeakGradientOn Set.univ f G ∧
      ∀ i, LocallyMemLp Set.univ (G i) 2 := by
  choose ζ hζ _ hζ1 V hV hBV hζV using fun n : ℕ => exists_cutoff_eq_one isOpen_univ
    (isCompact_closedBall (0 : R3) n) (Set.subset_univ _)
  choose G hG using fun n => h (ζ n) (hζ n) (hζ1 n)
  have h1 : ∀ (m n : ℕ) i, m ≤ n → ∀ᵐ x, x ∈ Metric.closedBall 0 (m : ℝ) → G m i x = G n i x :=
    fun m n i hmn => by
    have h4 := (hG m).sub (hG n)
    filter_upwards [HasWeakGradientOn.gradient_eq_zero (fun η hη _ => h4.weak η hη)
      (fun i => .of_memLp (h4.memLp_gradient i)) i] with x hx hxm
    refine sub_eq_zero.1 (hx (notMem_tsupport_iff_eventuallyEq.2 ?_))
    filter_upwards [(hV m).mem_nhds (hBV m hxm), (hV n).mem_nhds (hBV n
      (Metric.closedBall_subset_closedBall (Nat.cast_le.2 hmn) hxm))] with y hy hy'
    simp [hζV m y hy, hζV n y hy']
  have h2 : ∀ (n : ℕ) i, ∀ᵐ x, x ∈ Metric.closedBall 0 (n : ℝ) →
      G ⌈‖x‖⌉₊ i x = G n i x := fun n i => by
    filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 fun hmn : m ≤ n => h1 m n i hmn]
      with x hx hxn
    exact hx _ (Nat.ceil_le.2 (mem_closedBall_zero_iff.1 hxn)) (mem_closedBall_zero_iff.2
      (Nat.le_ceil _))
  have h3 : ∀ K : Set R3, IsCompact K → ∃ n : ℕ, K ⊆ Metric.closedBall 0 (n : ℝ) := fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨n, hr.trans (Metric.closedBall_subset_closedBall hn)⟩
  refine ⟨fun i x => G ⌈‖x‖⌉₊ i x, fun η hη _ i => ?_, fun i K _ hK => ?_⟩
  · obtain ⟨n, hn⟩ := h3 _ hη.compact.isCompact
    have h4 := (hG n).weak η hη i
    rw [integral_congr_ae (g := fun x => partialDeriv i η x • ζ n x • f x)
      (ae_of_all _ fun x => ?_), h4, integral_congr_ae ((h2 n i).mono fun x hx => ?_)]
    · by_cases hx' : x ∈ tsupport η
      · simp only [hx (hn hx')]
      · simp only [image_eq_zero_of_notMem_tsupport hx', zero_smul]
    · by_cases hx' : x ∈ tsupport η
      · simp only [hζV n x (hBV n (hn hx')), one_smul]
      · simp only [image_eq_zero_of_notMem_tsupport fun h5 => hx' (tsupport_partialDeriv η i h5),
          zero_smul]
  · obtain ⟨n, hn⟩ := h3 K hK
    refine MemLp.ae_eq ((ae_restrict_iff' hK.measurableSet).2 ((h2 n i).mono fun x hx hxK =>
      (hx (hn hxK)).symm)) (((hG n).memLp_gradient i).restrict K)

end MolecularGround
