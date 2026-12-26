module

public import MolecularGround.Analysis.FarPotential

/-!
# Slow variation in the electrons that leave

Proof of `SlowVariation`. The weight is `D|X| + f(X) + ½ log |X|`. Its second derivative
controls the gradient across the direction of `X`, and the drift controls the derivative along this
direction (`slow_algebra`). The other terms of the weighted inequality are `O((δ + 1/R)/|X|)`
(`exists_slow_pointwise`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The square of the drift and the second derivative together control the whole gradient. -/
lemma slow_algebra {D r ε W p A t K : ℝ} (hD : 0 < D) (hr : 0 < r) (hDr : 8 ≤ D * r)
    (hε : 0 ≤ ε) (hε' : ε ≤ D / 8) (hE : |A - D * p| ≤ ε * W + K / r * |t|) :
    D / (2 * r) * W ^ 2 ≤ A ^ 2 + (D * ((W ^ 2 - p ^ 2) / r) - ε / r * W ^ 2) +
      K ^ 2 / r ^ 2 * t ^ 2 := by
  have hE2 : (A - D * p) ^ 2 ≤ 2 * (ε ^ 2 * W ^ 2) + 2 * (K ^ 2 / r ^ 2 * t ^ 2) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [sq_abs] at h1
    refine h1.trans ?_
    have h2 : K ^ 2 / r ^ 2 * t ^ 2 = (K / r * |t|) ^ 2 := by
      rw [mul_pow, sq_abs, div_pow]
    rw [h2]
    nlinarith [sq_nonneg (ε * W - K / r * |t|)]
  have h3 : (D * p) ^ 2 ≤ 2 * A ^ 2 + 2 * (A - D * p) ^ 2 := by
    nlinarith [sq_nonneg (A + (A - D * p))]
  have h4 : ε ^ 2 * W ^ 2 ≤ D / 8 * (D / 8) * W ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [pow_two]
    exact mul_le_mul hε' hε' hε (by positivity)
  have h5 : D * r * (D / (2 * r) * W ^ 2) = D ^ 2 * W ^ 2 / 2 := by field_simp
  have h6 : D * r * (D * ((W ^ 2 - p ^ 2) / r) - ε / r * W ^ 2) =
      D ^ 2 * W ^ 2 - (D * p) ^ 2 - D * ε * W ^ 2 := by field_simp
  have h7 : D * ε * W ^ 2 ≤ D * (D / 8) * W ^ 2 := by gcongr
  have hT : 0 ≤ K ^ 2 / r ^ 2 * t ^ 2 := by positivity
  set T := K ^ 2 / r ^ 2 * t ^ 2
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < D * r)
  rw [mul_add, mul_add, h5, h6]
  have h8 : 8 * A ^ 2 ≤ D * r * A ^ 2 := mul_le_mul_of_nonneg_right hDr (sq_nonneg _)
  have h9 : 8 * T ≤ D * r * T := mul_le_mul_of_nonneg_right hDr hT
  have h10 : 0 ≤ D ^ 2 * W ^ 2 := by positivity
  nlinarith

/-- **The pointwise estimate.** -/
lemma exists_slow_pointwise (mol : Molecule) (e : Division n m q) {c a D : ℝ} (hc : 0 < c)
    (ha : 2 * a ≤ c) (hD : 0 < D) : ∃ R₀ ≥ 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ > 0, δ ≤ 1 → δ ≤ D / 16 →
    ∀ R ≥ R₀, ∀ f g : Config m → ℝ, ContDiffOn ℝ ∞ f {0}ᶜ → ContDiff ℝ ∞ g →
    (∀ X, R ≤ ‖X‖ → g =ᶠ[𝓝 X] radialWeight D (1 / 2) f) →
    ∀ (v : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ), ∀ᵐ x, x ∈ farRegion e c a δ R f →
      D / (2 * ‖e.leaving x‖) * ∑ p : Fin m × Fin 3,
        ‖weightedGradient (fun y => g (e.leaving y)) v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤
      ‖weightedDrift (fun y => g (e.leaving y)) v dv x‖ ^ 2 +
        weightedDensity mol (fun y => g (e.leaving y)) v dv x +
        C * (δ + 1 / R) / ‖e.leaving x‖ * ‖Real.exp (g (e.leaving x)) • v x‖ ^ 2 := by
  obtain ⟨R₁, hR₁, C₁, hC₁, hpt⟩ := exists_far_potential mol e hc ha hD.le (1 / 2)
  set K : ℝ := 1 / 2 * C₁ with hK
  refine ⟨max R₁ (8 / D), hR₁.trans (le_max_left _ _), C₁ + K ^ 2,
    by positivity, fun δ hδ0 hδ1 hδD R hR f g hf hg hfg v dv => ?_⟩
  have hR2 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := hR₁.trans hR2
  have hR3 : 8 / D ≤ R := (le_max_right _ _).trans hR
  set F : Config n → ℝ := fun y => g (e.leaving y) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_leaving hg
  filter_upwards [hpt δ hδ0.le hδ1 R hR2 f g hf hg hfg] with x h0 hx
  obtain ⟨d1, d2, b2, p3⟩ := h0 hx
  have hrR : R ≤ ‖e.leaving x‖ := hx.1
  set X := e.leaving x with hX
  set r := ‖X‖ with hr
  have hr0 : 0 < r := by linarith
  have hDr : 8 ≤ D * r := by
    have := hR3.trans hrR
    rw [div_le_iff₀ hD] at this
    linarith
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at d1 d2
  set ε := δ + 1 / 2 / r with hε
  have hεD : ε ≤ D / 8 := by
    have h1 : 1 / 2 / r ≤ D / 16 := by
      rw [div_le_iff₀ hr0]
      linarith
    linarith
  have key : ∀ (w : Config n) (t : ℝ), D / (2 * r) * ‖e.leaving w‖ ^ 2 ≤
      (fderiv ℝ F x w + 1 / 2 * Δ F x * t) ^ 2 + secondAlong F x w + K ^ 2 / r ^ 2 * t ^ 2 := by
    intro w t
    refine (slow_algebra (p := ⟪X, e.leaving w⟫_ℝ / r) (A := fderiv ℝ F x w + 1 / 2 * Δ F x * t)
      (K := K) (t := t) hD hr0 hDr (by positivity) hεD ?_).trans
      (add_le_add_left (add_le_add_right (d2 w) _) _)
    have h1 : |1 / 2 * Δ F x * t| ≤ K / r * |t| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (mul_le_mul_of_nonneg_left b2 (by norm_num)).trans (le_of_eq ?_)
      rw [hK]
      ring
    have h2 : fderiv ℝ F x w + 1 / 2 * Δ F x * t - D * (⟪X, e.leaving w⟫_ℝ / r) =
      (fderiv ℝ F x w - D * (⟪X, e.leaving w⟫_ℝ / r)) + 1 / 2 * Δ F x * t := by ring
    rw [h2]
    exact (abs_add_le _ _).trans (add_le_add (d1 w) h1)
  have p4 : -((C₁ + K ^ 2) * (δ + 1 / R) / r) + K ^ 2 / r ^ 2 ≤
      weightPotential F x - fderiv ℝ mol.coulombEnergy x (∇ F x) := by
    refine le_trans ?_ p3
    have h1 : 1 / r ≤ 1 / R := one_div_le_one_div_of_le (by linarith) hrR
    have h2 : C₁ * (δ + 1 / r) / r ≤ C₁ * (δ + 1 / R) / r := by gcongr
    have h3 : K ^ 2 / r ^ 2 ≤ K ^ 2 * (δ + 1 / R) / r := by
      rw [pow_two r, ← div_div, div_eq_mul_one_div (K ^ 2) r]
      gcongr
      linarith
    have h4 : (C₁ + K ^ 2) * (δ + 1 / R) / r =
      C₁ * (δ + 1 / R) / r + K ^ 2 * (δ + 1 / R) / r := by ring
    linarith
  -- The sum.
  set z : Fin n × Fin 3 → ℂ := fun i => weightedGradient F v dv i x with hz
  set u : ℂ := Real.exp (F x) • v x with hu
  have k1 := key (reV z) u.re
  have k2 := key (imV z) u.im
  have k3 := mul_le_mul_of_nonneg_right p4 (sq_nonneg ‖u‖)
  change D / (2 * r) * ∑ p : Fin m × Fin 3, ‖z (e (.inl p.1), p.2)‖ ^ 2 ≤ _
  rw [sum_norm_sq_leaving, norm_sq_weightedDrift, weightedDensity_eq hFs, mul_add]
  rw [add_mul, neg_mul] at k3
  have k4 : K ^ 2 / r ^ 2 * ‖u‖ ^ 2 = K ^ 2 / r ^ 2 * u.re ^ 2 + K ^ 2 / r ^ 2 * u.im ^ 2 := by
    rw [norm_sq_eq_re_im, mul_add]
  rw [k4] at k3
  linarith

/-- **Slow variation in the electrons that leave.** -/
theorem slowVariation (hWI : WeightedIdentity) : SlowVariation := by
  intro mol n m q e D L 𝒞 K _ hD h𝒞 hK hK𝒞
  obtain ⟨c, hc, hsupp⟩ := exists_support_subset_farRegion e h𝒞 hK hK𝒞
  obtain ⟨R₀, hR₀, C, hC, hpt⟩ := exists_slow_pointwise mol e (a := c / 2) hc (by linarith) hD
  have hC' : 0 < 4 / D + 4 * C / D + 1 := by positivity
  refine ⟨c / 2, by positivity, min 1 (D / 16), by positivity, R₀, by linarith,
    4 / D + 4 * C / D + 1, fun δ hδ R hR f v lv dv hv hu => ?_⟩
  set C' : ℝ := 4 / D + 4 * C / D + 1 with hC'def
  have hδ1 : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  by_cases hS : MemLp (fun x => (√‖e.leaving x‖ * Real.exp (e.exponent D f x)) •
      mol.shifted (L - 1 / 2 * D ^ 2) v lv x) 2 volume
  swap
  · have h1 : eLpNorm (fun x => (√‖e.leaving x‖ * Real.exp (e.exponent D f x)) •
        mol.shifted (L - 1 / 2 * D ^ 2) v lv x) 2 volume = ⊤ := by
      by_contra h
      exact hS (lt_top_iff_ne_top.2 h)
    rw [h1, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by simpa using hC'), add_top]
    exact le_top
  set s := farRegion e c (c / 2) δ R f with hs
  have hsc : IsClosed s := isClosed_farRegion e c _ δ hR0 hv.smooth
  have hv0 : ∀ x ∉ s, v x = 0 := hsupp _ δ R f v lv dv hv
  obtain ⟨g₀, hg₀, hfg₀⟩ := exists_radialWeight_extension hv.smooth D 0 hR0
  obtain ⟨g, hg, hfg⟩ := exists_radialWeight_extension hv.smooth D (1 / 2) hR0
  set F₀ : Config n → ℝ := fun y => g₀ (e.leaving y) with hF₀
  set F : Config n → ℝ := fun y => g (e.leaving y) with hF
  have hF₀s : ContDiff ℝ ∞ F₀ := contDiff_leaving hg₀
  -- The weights in the region.
  have hr1 : ∀ x ∈ s, 1 ≤ ‖e.leaving x‖ := fun x hx => hR1.trans hx.1
  have lift : ∀ {φ ψ : Config m → ℝ} {x : Config n}, φ =ᶠ[𝓝 (e.leaving x)] ψ →
      (fun y => φ (e.leaving y)) =ᶠ[𝓝 x] fun y => ψ (e.leaving y) := fun h =>
    (e.continuous_leaving.tendsto _).eventually h
  have w0 : ∀ x ∈ s, F₀ =ᶠ[𝓝 x] e.exponent D f := by
    intro x hx
    filter_upwards [lift (hfg₀ _ hx.1)] with y hy
    change g₀ (e.leaving y) = _
    rw [hy, radialWeight, zero_mul, add_zero, Division.exponent]
  have w1 : ∀ x ∈ s, F =ᶠ[𝓝 x] fun y => F₀ y + 1 / 2 * Real.log ‖e.leaving y‖ := by
    intro x hx
    filter_upwards [lift (hfg _ hx.1), w0 x hx] with y hy hy0
    change g (e.leaving y) = _
    rw [hy, hy0, radialWeight, Division.exponent]
  have w2 : ∀ x ∈ s, Real.exp (1 / 2 * Real.log ‖e.leaving x‖) = √‖e.leaving x‖ := by
    intro x hx
    have hr0 : 0 < ‖e.leaving x‖ := by linarith [hr1 x hx]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr0, mul_comm]
  have w3 : ∀ x ∈ s, Real.exp (F x) = √‖e.leaving x‖ * Real.exp (e.exponent D f x) := by
    intro x hx
    rw [(w1 x hx).self_of_nhds, Real.exp_add, w2 x hx, (w0 x hx).self_of_nhds, mul_comm]
  have hz := ae_weightedGradient_eq_zero F hv.memH2.hasH1Gradient hsc hv0
  have hz0 := ae_weightedGradient_eq_zero F₀ hv.memH2.hasH1Gradient hsc hv0
  have hz1 := ae_weightedGradient_eq_zero (e.exponent D f) hv.memH2.hasH1Gradient hsc hv0
  -- The weighted inequality.
  have hu' : MemLp (fun x => Real.exp (F x) • v x) 2 volume := by
    refine hu.ae_eq (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · simp only [w3 x hx]
    · simp [hv0 x hx]
  have hSe : (fun x => (√‖e.leaving x‖ * Real.exp (e.exponent D f x)) •
      mol.shifted (L - 1 / 2 * D ^ 2) v lv x) =ᵐ[volume]
      fun x => Real.exp (F x) • mol.shifted (L - 1 / 2 * D ^ 2) v lv x := by
    filter_upwards [ae_shifted_eq_zero (mol := mol) (E := L - 1 / 2 * D ^ 2) hv.memH2 hsc hv0]
      with x hx
    by_cases hxs : x ∈ s
    · simp only [w3 x hxs]
    · simp only [hx hxs, smul_zero]
  have hS' := hS.ae_eq hSe
  obtain ⟨M, hM⟩ := isTameOn_farWeight (e := e) (c := c) (a := c / 2) hδ1 hR1 hv.smooth hg hfg
  obtain ⟨h1, h2⟩ := weighted_inequality_source hWI hv.memH2 hsc hv0 hM hu' hS'
  have iA := (hM.memLp_weightedDrift hv0 h1 hz).integrable_norm_pow two_ne_zero
  have iB := hM.integrable_weightedDensity (mol := mol) hv0 h1 hz
  -- The function without the logarithm.
  have hU : MemLp (fun x => Real.exp (e.exponent D f x) • v x) 2 volume := by
    have h3 : (fun x => Real.exp (F₀ x) • v x) = fun x => Real.exp (e.exponent D f x) • v x := by
      funext x
      by_cases hx : x ∈ s
      · rw [(w0 x hx).self_of_nhds]
      · simp [hv0 x hx]
    rw [← h3]
    refine hu'.mono ((Real.continuous_exp.comp hF₀s.continuous).aestronglyMeasurable.smul
      hv.memH2.hasH1Gradient.memLp.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, w3 x hx, (w0 x hx).self_of_nhds]
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
        (norm_nonneg _)
      exact Real.one_le_sqrt.2 (hr1 x hx)
    · simp [hv0 x hx]
  have iU := hU.integrable_norm_pow two_ne_zero
  -- The pointwise estimate.
  have main : ∀ᵐ x, ∑ p : Fin m × Fin 3,
      ‖weightedGradient (e.exponent D f) v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤
        4 / D * (‖weightedDrift F v dv x‖ ^ 2 + weightedDensity mol F v dv x) +
          (4 * C / D + 1) * (δ + 1 / R) * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 := by
    filter_upwards [hpt δ hδ.1 hδ1 (hδ.2.trans (min_le_right _ _)) R hR f g hv.smooth hg hfg v dv,
      hz, hz1] with x h3 h4 h5
    by_cases hx : x ∈ s
    swap
    · simp [weightedDrift, weightedDensity, hessianForm, h4 hx, h5 hx, hv0 x hx]
    specialize h3 hx
    have hr0 : 0 < ‖e.leaving x‖ := by linarith [hr1 x hx]
    obtain ⟨d1, d2⟩ := sum_partialDeriv_log_sq e (1 / 2) (norm_pos_iff.1 hr0)
    have h0 : F x = F₀ x + 1 / 2 * Real.log ‖e.leaving x‖ := (w1 x hx).self_of_nhds
    have h6 : ∀ i, ‖e.leaving x‖ * ‖weightedGradient (e.exponent D f) v dv i x‖ ^ 2 ≤
        2 * ‖weightedGradient F v dv i x‖ ^ 2 +
          2 * (partialDeriv i (fun y => 1 / 2 * Real.log ‖e.leaving y‖) x ^ 2 *
            ‖Real.exp (F x) • v x‖ ^ 2) := by
      intro i
      have h7 := norm_sq_weightedGradient_le (v := v) (dv := dv)
        (hF₀s.differentiable (by simp) x) d1 i
      rwa [w2 x hx, Real.sq_sqrt hr0.le, ← weightedGradient_congr (w1 x hx),
        weightedGradient_congr (w0 x hx), ← h0] at h7
    have h8 : ‖Real.exp (F x) • v x‖ ^ 2 =
        ‖e.leaving x‖ * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 := by
      rw [w3 x hx, mul_smul, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hr0.le]
    have h9 := Finset.sum_le_sum fun (p : Fin m × Fin 3) (_ : p ∈ Finset.univ) =>
      h6 (e (.inl p.1), p.2)
    have h10 : ∑ p : Fin m × Fin 3, partialDeriv (e (.inl p.1), p.2)
        (fun y => 1 / 2 * Real.log ‖e.leaving y‖) x ^ 2 ≤ 1 / (4 * ‖e.leaving x‖ ^ 2) := by
      refine le_trans ?_ (d2.trans (le_of_eq (by ring)))
      have hinj : Function.Injective fun p : Fin m × Fin 3 => (e (.inl p.1), p.2) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simpa using h
      rw [← Finset.sum_image (f := fun i =>
        partialDeriv i (fun y => 1 / 2 * Real.log ‖e.leaving y‖) x ^ 2) hinj.injOn]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul] at h9
    rw [h8] at h3 h9
    set r := ‖e.leaving x‖ with hr
    set U := ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 with hUdef
    set T := ‖weightedDrift F v dv x‖ ^ 2 + weightedDensity mol F v dv x with hT
    set G₀ := ∑ p : Fin m × Fin 3,
      ‖weightedGradient (e.exponent D f) v dv (e (.inl p.1), p.2) x‖ ^ 2 with hG₀
    set G := ∑ p : Fin m × Fin 3, ‖weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2 with hG
    have hU0 : 0 ≤ U := sq_nonneg _
    have hrR : R ≤ r := hx.1
    have h11 := h9.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ r * U)) zero_le_two) _)
    have h12 : 2 * (1 / (4 * r ^ 2) * (r * U)) ≤ r * (1 / R * U) := by
      have h13 : 1 / (2 * r ^ 2) ≤ 1 / R :=
        one_div_le_one_div_of_le hR0 (by nlinarith [hr1 x hx])
      calc _ = r * (1 / (2 * r ^ 2) * U) := by
            field_simp
            ring
        _ ≤ _ := by gcongr
    have h14 : 2 * G ≤ r * (4 / D * (T + C * (δ + 1 / R) * U)) := by
      have h15 : D / (2 * r) * G ≤ T + C * (δ + 1 / R) * U := by
        refine h3.trans (le_of_eq ?_)
        field_simp
      calc 2 * G = 4 * r / D * (D / (2 * r) * G) := by
            field_simp
            ring
        _ ≤ 4 * r / D * (T + C * (δ + 1 / R) * U) := by gcongr
        _ = _ := by ring
    have h16 : r * G₀ ≤ r * (4 / D * (T + C * (δ + 1 / R) * U) + 1 / R * U) := by
      rw [mul_add]
      linarith
    refine (le_of_mul_le_mul_left h16 hr0).trans ?_
    have h17 : 1 / R * U ≤ (δ + 1 / R) * U :=
      mul_le_mul_of_nonneg_right (by linarith [hδ.1]) hU0
    refine (add_le_add_right h17 _).trans (le_of_eq ?_)
    ring
  -- Integration.
  have iT : Integrable fun x => ‖weightedDrift F v dv x‖ ^ 2 + weightedDensity mol F v dv x :=
    iA.add iB
  have iR := (iT.const_mul (4 / D)).add
    (iU.const_mul ((4 * C / D + 1) * (δ + 1 / R)))
  have hG : ∀ p : Fin m × Fin 3,
      MemLp (weightedGradient (e.exponent D f) v dv (e (.inl p.1), p.2)) 2 volume := by
    intro p
    have h3 : AEStronglyMeasurable (weightedGradient (e.exponent D f) v dv (e (.inl p.1), p.2))
        volume := by
      have h4 : AEStronglyMeasurable (weightedGradient F₀ v dv (e (.inl p.1), p.2)) volume :=
        (Real.continuous_exp.comp hF₀s.continuous).aestronglyMeasurable.smul
          ((hv.memH2.hasH1Gradient.memLp_gradient _).aestronglyMeasurable.add
            ((contDiff_partialDeriv hF₀s _).continuous.aestronglyMeasurable.smul
              hv.memH2.hasH1Gradient.memLp.aestronglyMeasurable))
      refine h4.congr ?_
      filter_upwards [hz0, hz1] with x h5 h6
      by_cases hx : x ∈ s
      · exact weightedGradient_congr (w0 x hx) _
      · rw [h5 hx, h6 hx]
    refine (memLp_two_iff_integrable_sq_norm h3).2 (iR.mono' (h3.norm.pow 2) ?_)
    filter_upwards [main] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun p : Fin m × Fin 3 =>
      ‖weightedGradient (e.exponent D f) v dv (e (.inl p.1), p.2) x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)).trans hx
  have h3 : ∑ p : Fin m × Fin 3,
      ∫ x, ‖weightedGradient (e.exponent D f) v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤
      C' * (δ + 1 / R) * (∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) +
        C' * ∫ x, ‖Real.exp (F x) • mol.shifted (L - 1 / 2 * D ^ 2) v lv x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun p _ => (hG p).integrable_norm_pow two_ne_zero]
    refine (integral_mono_ae (integrable_finsetSum _ fun p _ =>
      (hG p).integrable_norm_pow two_ne_zero) iR main).trans ?_
    have h4 : ∫ x, (4 / D * (‖weightedDrift F v dv x‖ ^ 2 + weightedDensity mol F v dv x) +
        (4 * C / D + 1) * (δ + 1 / R) * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) =
        4 / D * ((∫ x, ‖weightedDrift F v dv x‖ ^ 2) + ∫ x, weightedDensity mol F v dv x) +
        (4 * C / D + 1) * (δ + 1 / R) * ∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 := by
      rw [integral_add (iT.const_mul _) (iU.const_mul _), integral_const_mul, integral_const_mul,
        integral_add iA iB]
    refine (le_of_eq h4).trans ?_
    rw [add_comm]
    have h5 : 0 ≤ ∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h6 : 0 ≤ ∫ x, ‖Real.exp (F x) • mol.shifted (L - 1 / 2 * D ^ 2) v lv x‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hδR : 0 ≤ δ + 1 / R := by
      have := hδ.1
      positivity
    refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδR) h5)
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ h6))
    · rw [hC'def]
      have : 0 < 4 / D := by positivity
      linarith
    · rw [hC'def]
      have : 0 ≤ 4 * C / D := by positivity
      linarith
  have hδR : 0 ≤ C' * (δ + 1 / R) := by
    have := hδ.1
    positivity
  rw [Finset.sum_congr rfl fun p _ => eLpNorm_sq_eq_ofReal (hG p), eLpNorm_sq_eq_ofReal hU,
    eLpNorm_congr_ae hSe, eLpNorm_sq_eq_ofReal hS',
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _,
    ← ENNReal.ofReal_mul hδR, ← ENNReal.ofReal_mul hC'.le,
    ← ENNReal.ofReal_add (mul_nonneg hδR (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg hC'.le (integral_nonneg fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal h3

end MolecularGround
