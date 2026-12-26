module

public import MolecularGround.Analysis.RealScale
public import MolecularGround.FormalSolutions

/-!
# The leading term against the gain

At a real scale `x` the averages of `e^{D|X|} |X|^γ Ψ(X)`, with the exponent `γ` of the leading
term, tend to zero if `x` is large (`IsFastContinuation.exists_average_tendsto`): the exponent
differs from the one of `scaleWeight` by a bounded amount (`exists_tagExponent_le`), and the gain is
a power of `S` proportional to `x`.
-/

open MeasureTheory Set Topology Metric Filter
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {X₀ : Config n} {S D γ ρ c C : ℝ} {y : Config n} {P : Set (Config n)}

/-- Distances after the scaling. -/
lemma IsPatch.stretch_distances (hP : IsPatch j c P) (hc : 0 < c) {x : ℝ} (hx : 2 ≤ x)
    (hxc : 4 / c ≤ x) (hy : y ∈ P) :
    x * ‖others j y‖ ≤ ‖stretch j x y‖ ∧ 1 ≤ ‖stretch j x y‖ ∧ ‖stretch j x y‖ ≤ 4 * x ∧
      (∀ i, pos (stretch j x y) i ≠ 0) ∧
      ∀ i k, i ≠ k → 2 / 5 * c * x ≤ dist (pos (stretch j x y) i) (pos (stretch j x y) k) := by
  have r1 := hP.others_ge y hy
  have r2 := hP.others_le y hy
  have s1 := hP.pos_ge y hy
  have s2 := hP.pos_le y hy
  have hx0 : 0 < x := by linarith
  have hcx : 4 ≤ c * x := by rwa [div_le_iff₀' hc] at hxc
  have h1 : ‖stretch j x y‖ ^ 2 = x ^ 2 * ‖others j y‖ ^ 2 + ‖pos y j‖ ^ 2 := by
    rw [stretch_eq, norm_rescale_sq, one_pow, one_mul]
  have h2 : x * ‖others j y‖ ≤ ‖stretch j x y‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [h1, mul_pow]
    linarith [sq_nonneg ‖pos y j‖]
  have hself : pos (stretch j x y) j = pos y j := by
    rw [stretch_eq, pos_rescale_self, one_smul]
  have hother : ∀ i, i ≠ j → pos (stretch j x y) i = x • pos y i := fun i hi => by
    rw [stretch_eq, pos_rescale_of_ne hi]
  have h3 : ∀ i, i ≠ j → 2 / 5 * c * x ≤ dist (x • pos y i) (pos y j) := fun i hi => by
    have h4 := (hP.separated y hy i hi).1
    have h5 : x * (c * ‖others j y‖) ≤ ‖x • pos y i‖ := by
      rw [norm_smul, Real.norm_of_nonneg hx0.le]
      gcongr
    have h6 := norm_sub_norm_le (x • pos y i) (pos y j)
    have h7 : c * x * (4 / 5) ≤ c * x * ‖others j y‖ := by gcongr
    rw [dist_eq_norm]
    linarith
  refine ⟨h2, by nlinarith, ?_, fun i => ?_, fun i k hik => ?_⟩
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h4 : ‖others j y‖ ^ 2 ≤ (8 / 5) ^ 2 := by gcongr
    have h5 : ‖pos y j‖ ^ 2 ≤ (8 / 5) ^ 2 := by gcongr
    have h6 : 2 ^ 2 ≤ x ^ 2 := by gcongr
    rw [h1]
    nlinarith [sq_nonneg x]
  · by_cases hi : i = j
    · rw [hi, hself, ← norm_pos_iff]
      linarith
    · rw [hother i hi]
      refine smul_ne_zero hx0.ne' (norm_pos_iff.1 ?_)
      have := (hP.separated y hy i hi).1
      have : 0 < c * ‖others j y‖ := by positivity
      linarith
  · by_cases hi : i = j
    · subst hi
      rw [hself, hother k hik.symm, dist_comm]
      exact h3 k hik.symm
    · by_cases hk : k = j
      · subst hk
        rw [hself, hother i hi]
        exact h3 i hi
      · rw [hother i hi, hother k hk, dist_smul₀, Real.norm_of_nonneg hx0.le, dist_eq_norm]
        have h4 := (hP.separated y hy i hi).2 k hk hik.symm
        have h5 : c * (4 / 5) ≤ c * ‖others j y‖ := by gcongr
        nlinarith

/-- The exponent of the leading term is at most `-γ x |x'| / |y|`, up to a constant. -/
lemma exists_tagExponent_le (mol : Molecule) (hZ : 0 ≤ mol.totalCharge) (hD : 0 < D) (hc : 0 < c)
    (n : ℕ) : ∃ c₀ ≥ 0, ∀ (j : Fin n) (P : Set (Config n)), IsPatch j c P → ∀ x ≥ 2, 4 / c ≤ x →
      ∀ y ∈ P, tagExponent mol 0 D (stretch j x y) ≤
        c₀ - mol.totalCharge / D * x * (‖others j y‖ / ‖pos y j‖) := by
  refine ⟨3 * n + n * (n * (10 / c)) / D, by positivity, fun j P hP x hx hxc y hy => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP.stretch_distances hc hx hxc hy
  have hx0 : 0 < x := by linarith
  have hs : 0 < ‖pos y j‖ := by linarith [hP.pos_ge y hy]
  set X := stretch j x y with hX
  have hself : pos X j = pos y j := by
    rw [hX, stretch_eq, pos_rescale_self, one_smul]
  have h6 : 1 / ‖pos y j‖ ≤ ∑ i, 1 / ‖pos X i‖ := by
    rw [← hself]
    exact Finset.single_le_sum (f := fun i => 1 / ‖pos X i‖) (fun i _ => by positivity)
      (Finset.mem_univ j)
  have h7 : ‖X‖ * ∑ i, ∑ k, (if i < k then 1 / dist (pos X i) (pos X k) else 0) ≤
      n * (n * (10 / c)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (n * (10 / c)) fun i _ => ?_).trans_eq (by simp)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (10 / c) fun k _ => ?_).trans_eq (by simp)
    split_ifs with hik
    · have h8 := h5 i k hik.ne
      calc ‖X‖ * (1 / dist (pos X i) (pos X k)) ≤ 4 * x * (1 / (2 / 5 * c * x)) := by gcongr
        _ = 10 / c := by field_simp; norm_num
    · rw [mul_zero]
      positivity
  have h9 : mol.totalCharge * (x * ‖others j y‖ * (1 / ‖pos y j‖)) ≤
      mol.totalCharge * (‖X‖ * ∑ i, 1 / ‖pos X i‖) := by gcongr
  calc tagExponent mol 0 D X = (3 * (n : ℝ) - 1) / 2 +
        (‖X‖ * (∑ i, ∑ k, if i < k then 1 / dist (pos X i) (pos X k) else 0) -
          mol.totalCharge * (‖X‖ * ∑ i, 1 / ‖pos X i‖)) / D := by
        rw [tagExponent]
        push_cast
        ring
    _ ≤ 3 * (n : ℝ) + (n * (n * (10 / c)) -
          mol.totalCharge * (x * ‖others j y‖ * (1 / ‖pos y j‖))) / D := by
        gcongr
        have : (0 : ℝ) ≤ n := by positivity
        linarith
    _ = _ := by ring

/-- The weight of the leading term is bounded by `scaleWeight` times a power of `S`. -/
lemma leading_weight_le (hP : IsPatch j c P) (hc : 0 < c) (hγ : 0 ≤ γ) {x c₀ t : ℝ} (hx : 2 ≤ x)
    (hxc : 4 / c ≤ x) (hS : 1 ≤ S) (hy : y ∈ P) (hc₀ : 0 ≤ c₀)
    (ht : t ≤ c₀ - γ * x * (‖others j y‖ / ‖pos y j‖)) :
    Real.exp (D * ‖S • stretch j x y‖) * ‖S • stretch j x y‖ ^ t ≤
      Real.exp (c₀ * Real.log (4 * x) + c₀ * Real.log S) * ‖scaleWeight D γ j S x y‖ := by
  obtain ⟨h1, h2, h3, -, -⟩ := hP.stretch_distances hc hx hxc hy
  have hx0 : 0 < x := by linarith
  have hS0 : 0 < S := by linarith
  have hr : 0 < ‖others j y‖ := by linarith [hP.others_ge y hy]
  have hs : 0 < ‖pos y j‖ := by linarith [hP.pos_ge y hy]
  set X := stretch j x y with hX
  have hX0 : 0 < ‖X‖ := by linarith
  have h4 : complexRadius (x * ‖others j y‖) ‖pos y j‖ = (‖X‖ : ℝ) := by
    rw [← Complex.ofReal_mul, complexRadius_ofReal (by positivity)]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _)).2 ?_
    rw [← sq, hX, stretch_eq, norm_rescale_sq]
    ring
  have h5 : ‖scaleWeight D γ j S x y‖ = Real.exp (D * S * ‖X‖ -
      γ * x * (‖others j y‖ / ‖pos y j‖) * (Real.log S - 2 * Real.log x)) := by
    rw [scaleWeight, h4, ← Complex.ofReal_log hx0.le, Complex.norm_exp]
    congr 1
    rw [← Complex.ofReal_re (D * S * ‖X‖ -
      γ * x * (‖others j y‖ / ‖pos y j‖) * (Real.log S - 2 * Real.log x))]
    push_cast
    rfl
  rw [h5, norm_smul, Real.norm_of_nonneg hS0.le, Real.rpow_def_of_pos (by positivity),
    ← Real.exp_add, ← Real.exp_add, Real.log_mul hS0.ne' hX0.ne']
  refine Real.exp_le_exp.2 ?_
  have l1 : 0 ≤ Real.log S := Real.log_nonneg hS
  have l2 : 0 ≤ Real.log ‖X‖ := Real.log_nonneg h2
  have l3 : Real.log ‖X‖ ≤ Real.log (4 * x) := Real.log_le_log hX0 h3
  have l4 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set g := γ * x * (‖others j y‖ / ‖pos y j‖) with hg
  have hg0 : 0 ≤ g := by positivity
  have l5 : (Real.log S + Real.log ‖X‖) * t ≤ (Real.log S + Real.log ‖X‖) * (c₀ - g) := by gcongr
  have l6 : c₀ * Real.log ‖X‖ ≤ c₀ * Real.log (4 * x) := by gcongr
  have l7 : 0 ≤ g * Real.log ‖X‖ := by positivity
  have l8 : 0 ≤ g * Real.log x := by positivity
  linarith

variable {mol : Molecule} {Ψ : Config n → ℂ} {u : ℝ → Config n → ℂ}

/-- The integral of the leading weight on a patch. -/
lemma IsFastContinuation.lintegral_leading_le (h : IsFastContinuation mol D j c C Ψ u)
    (hC : 1 ≤ C) (hD : 0 < D) (hP : IsPatch j c P) (hc : 0 < c) (hγ : 0 ≤ γ) {x c₀ M B : ℝ}
    (hx : 2 ≤ x) (hxc : 4 / c ≤ x) (hS : 2 * C ≤ S) (hM : 0 ≤ M) (hc₀ : 0 ≤ c₀)
    {t : Config n → ℝ}
    (ht : ∀ y ∈ P, t (stretch j x y) ≤ c₀ - γ * x * (‖others j y‖ / ‖pos y j‖))
    {a : Config n → ℝ} (ha : ∀ Y, |a Y| ≤ M) (haP : Function.support a ⊆ stretch j x '' P)
    (hκ : (x : ℂ) ∈ scaleSet C S)
    (hB : eLpNorm (fun y => scaleWeight D γ j S x y * atScale j u x (S • y)) 2
      (volume.restrict P) ≤ ENNReal.ofReal B) :
    ∫⁻ Y, ‖(a Y * (Real.exp (D * ‖S • Y‖) * ‖S • Y‖ ^ t Y)) • u 0 (S • Y)‖ₑ ≤
      ENNReal.ofReal (x ^ Module.finrank ℝ (Config n)) *
        (ENNReal.ofReal (M * Real.exp (c₀ * Real.log (4 * x) + c₀ * Real.log S)) *
          (ENNReal.ofReal B * volume P ^ (1 / 2 : ℝ))) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hS1 : 1 ≤ S := by linarith
  set F : Config n → ℂ := fun Y =>
    (a Y * (Real.exp (D * ‖S • Y‖) * ‖S • Y‖ ^ t Y)) • u 0 (S • Y) with hF
  have himage : stretch j x '' P = rescale j x 1 '' P := image_congr fun y _ => stretch_eq x y
  have hm : MeasurableSet (rescale j x 1 '' P) :=
    (hP.compact.image (continuous_rescale _ _)).measurableSet
  have h1 : ∫⁻ Y, ‖F Y‖ₑ ≤ ∫⁻ Y in rescale j x 1 '' P, ‖F Y‖ₑ := by
    rw [← lintegral_indicator hm]
    refine lintegral_mono fun Y => ?_
    by_cases hY : Y ∈ rescale j x 1 '' P
    · rw [indicator_of_mem hY]
    · have h2 : a Y = 0 := by
        by_contra h3
        exact hY (himage ▸ haP h3)
      simp [hF, h2]
  refine h1.trans (((lintegral_image_rescale hx1 le_rfl P _).2 x le_rfl hx1).trans ?_)
  gcongr
  have h2 := h.aestronglyMeasurable_scaleWeight_mul hC hD hP hS hκ γ
  have h3 : ∀ y ∈ P, ‖F (rescale j x 1 y)‖ₑ ≤
      ENNReal.ofReal (M * Real.exp (c₀ * Real.log (4 * x) + c₀ * Real.log S)) *
        ‖scaleWeight D γ j S x y * atScale j u x (S • y)‖ₑ := fun y hy => by
    have h4 : atScale j u x (S • y) = u 0 (S • stretch j x y) := by
      rw [atScale, Complex.ofReal_im, Complex.ofReal_re, neg_zero, zero_div, stretch_smul,
        stretch_eq, ← rescale_same (j := j) S, rescale_rescale, mul_one, mul_comm x]
    have h5 := leading_weight_le (D := D) hP hc hγ hx hxc hS1 hy hc₀ (ht y hy)
    rw [← stretch_eq, hF, h4]
    beta_reduce
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : ‖a (stretch j x y) * (Real.exp (D * ‖S • stretch j x y‖) *
        ‖S • stretch j x y‖ ^ t (stretch j x y))‖ ≤
        M * (Real.exp (c₀ * Real.log (4 * x) + c₀ * Real.log S) *
          ‖scaleWeight D γ j S x y‖) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (ha _) h5 (by positivity) hM
    calc _ = _ := norm_smul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
      _ = _ := by
        rw [norm_mul (scaleWeight D γ j S x y)]
        ring
  refine (setLIntegral_mono' hP.compact.measurableSet h3).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  rw [← eLpNorm_one_eq_lintegral_eNorm h2]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two h2).trans ?_
  rw [Measure.restrict_apply_univ]
  norm_num
  gcongr

/-- **The averages tend to zero.** For large `x` the averages with the weight of the leading term
tend to zero, for all test functions on the patch at the scale `x` in the other electrons. -/
theorem IsFastContinuation.exists_average_tendsto (h : IsFastContinuation mol D j c C Ψ u)
    (hC : 1 ≤ C) (hD : 0 < D) (hZ : 0 < mol.totalCharge) (hc : 0 < c) (hρ : 0 < ρ)
    (hX : ‖pos X₀ j‖ = 1) (hδ : 3 * ρ ≤ 1 / 20) (hP : IsPatch j c (conePatch j X₀ (3 * ρ)))
    (hP' : IsPatch j c (conePatch j X₀ ρ)) :
    ∃ X₂ : ℝ, ∀ x ≥ X₂, ∀ a : Config n → ℝ, IsTest a →
      tsupport a ⊆ stretch j x '' conePatch j X₀ ρ →
      Tendsto (fun R : ℝ => ∫ Y, (a Y * (Real.exp (D * ‖R • Y‖) *
        ‖R • Y‖ ^ tagExponent mol 0 D Y)) • Ψ (R • Y)) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, N, X₁, hX₁, G, h1⟩ := h.exists_real_bound hC hD hZ hρ hX hδ hP hP'
  obtain ⟨c₀, hc₀, h2⟩ := exists_tagExponent_le mol hZ.le hD hc n
  refine ⟨max X₁ (max (2 * C + 1) (max (4 / c) ((c₀ + N + 1) / c₁))), fun x hx a ha haP => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hx
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  rw [div_le_iff₀ hc₁] at hx4
  obtain ⟨S₀, h3⟩ := h1 x hx1
  obtain ⟨M, hM⟩ := ha.2.exists_bound_of_continuous ha.1.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hV : volume (conePatch j X₀ ρ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hP'.compact.measure_lt_top.ne
  set V := (volume (conePatch j X₀ ρ) ^ (1 / 2 : ℝ)).toReal with hVd
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set Q := x ^ Module.finrank ℝ (Config n) * (M * Real.exp (c₀ * Real.log (4 * x)) *
    (Real.exp (G x) * V)) with hQ
  have hx0 : 0 < x := by linarith
  refine squeeze_zero_norm' (a := fun R => Q / R) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop S₀, eventually_ge_atTop (2 * C)] with R hR1 hR2
  have hR0 : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have h4 : ∫ Y, (a Y * (Real.exp (D * ‖R • Y‖) * ‖R • Y‖ ^ tagExponent mol 0 D Y)) • Ψ (R • Y) =
      ∫ Y, (a Y * (Real.exp (D * ‖R • Y‖) * ‖R • Y‖ ^ tagExponent mol 0 D Y)) • u 0 (R • Y) := by
    refine integral_congr_ae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume hR0.ne').ae h.zero] with Y hY
    rw [hY]
  have hκ : (x : ℂ) ∈ scaleSet C R := by
    refine ⟨by rw [Complex.ofReal_re]; linarith, ?_⟩
    rw [Complex.ofReal_im, Complex.ofReal_re, neg_zero, zero_div, abs_zero, add_zero, Real.one_rpow]
    nlinarith
  have h5 := h.lintegral_leading_le (γ := mol.totalCharge / D) (t := tagExponent mol 0 D) hC hD hP'
    hc (by positivity) (by linarith) hx3 hR2 hM0 hc₀
    (fun y hy => h2 j _ hP' x (by linarith) hx3 y hy) hM ((subset_tsupport a).trans haP) hκ
    (h3 R hR1)
  rw [h4]
  have h6 : ‖∫ Y, (a Y * (Real.exp (D * ‖R • Y‖) * ‖R • Y‖ ^ tagExponent mol 0 D Y)) •
      u 0 (R • Y)‖ₑ ≤ ENNReal.ofReal (Q / R) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (h5.trans ?_)
    rw [← ENNReal.ofReal_toReal hV, ← hVd, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : Real.exp (c₀ * Real.log R) * Real.exp ((N - c₁ * x) * Real.log R) ≤ 1 / R := by
      rw [← Real.exp_add, one_div, ← Real.exp_log (inv_pos.2 hR0), Real.log_inv]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc _ = Q * (Real.exp (c₀ * Real.log R) * Real.exp ((N - c₁ * x) * Real.log R)) := by
          rw [hQ, Real.exp_add, Real.exp_add]
          ring
      _ ≤ Q * (1 / R) := by gcongr
      _ = Q / R := mul_one_div _ _
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6

end MolecularGround
