module

public import MolecularGround.Analysis.FastWeight
public import MolecularGround.Analysis.SectorContinuation
public import MolecularGround.Analysis.QuantitativeInteriorCutoff

/-!
# Cutoffs in the direction and in the distance

Two cutoffs in the direction, one for the weight and one for the estimate, a cutoff in the distance,
and the compact set of configurations of order one that belongs to a ball of directions.
-/

open Set Topology Metric
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {X₀ : Config n} {ρ L r₀ R₁ M q : ℝ}

/-- Two smooth functions of the direction: `η` is zero in the ball of radius `ρ` and one outside of
the ball of radius `2ρ`, and `b` is one in that ball and zero outside of the ball of radius `3ρ`. -/
structure IsDirectionCut (X₀ : Config n) (ρ L : ℝ) (η b : Config n → ℝ) : Prop where
  smooth_left : ContDiff ℝ ∞ η
  smooth_right : ContDiff ℝ ∞ b
  left_mem : ∀ y, η y ∈ Icc (0 : ℝ) 1
  right_mem : ∀ y, b y ∈ Icc (0 : ℝ) 1
  left_eq_zero : ∀ y ∈ closedBall X₀ ρ, η y = 0
  left_eq_one : ∀ y ∉ ball X₀ (2 * ρ), η y = 1
  right_eq_one : ∀ y ∈ closedBall X₀ (2 * ρ), b y = 1
  right_eq_zero : ∀ y ∉ ball X₀ (3 * ρ), b y = 0
  left_le : ∀ y, ‖fderiv ℝ η y‖ ≤ L
  right_le : ∀ y, ‖fderiv ℝ b y‖ ≤ L

lemma exists_isDirectionCut (X₀ : Config n) (hρ : 0 < ρ) :
    ∃ L ≥ 0, ∃ η b, IsDirectionCut X₀ ρ L η b := by
  let f₁ : ContDiffBump X₀ := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  let f₂ : ContDiffBump X₀ := ⟨2 * ρ, 3 * ρ, by linarith, by linarith⟩
  have hb : ∀ f : ContDiffBump X₀, ∃ L ≥ 0, ∀ y, ‖fderiv ℝ f y‖ ≤ L := fun f => by
    obtain ⟨L, hL⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      (f.contDiff.continuous_fderiv (n := ∞) (by simp))
    exact ⟨L, (norm_nonneg _).trans (hL 0), hL⟩
  obtain ⟨L₁, h1, h2⟩ := hb f₁
  obtain ⟨L₂, h3, h4⟩ := hb f₂
  refine ⟨max L₁ L₂, h1.trans (le_max_left _ _), fun y => 1 - f₁ y, f₂,
    contDiff_const.sub f₁.contDiff, f₂.contDiff,
    fun y => ⟨by linarith [f₁.le_one (x := y)], by linarith [f₁.nonneg (x := y)]⟩,
    fun y => ⟨f₂.nonneg, f₂.le_one⟩, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y => ?_, fun y => (h4 y).trans (le_max_right _ _)⟩
  · rw [f₁.one_of_mem_closedBall hy, sub_self]
  · rw [f₁.zero_of_le_dist (not_lt.1 hy), sub_zero]
  · exact f₂.one_of_mem_closedBall hy
  · exact f₂.zero_of_le_dist (not_lt.1 hy)
  · rw [fderiv_const_sub, norm_neg]
    exact (h2 y).trans (le_max_left _ _)

/-- A smooth cutoff in the distance that is one between `2r₀` and `R₁`. -/
structure IsRadialCut (r₀ R₁ M : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  mem : ∀ r, g r ∈ Icc (0 : ℝ) 1
  eq_zero_left : ∀ r ≤ r₀, g r = 0
  eq_zero_right : ∀ r ≥ 2 * R₁, g r = 0
  eq_one : ∀ r ∈ Icc (2 * r₀) R₁, g r = 1
  deriv_le : ∀ r > 0, |deriv g r| ≤ M / r

lemma exists_isRadialCut : ∃ M ≥ 0, ∀ r₀ R₁ : ℝ, 0 < r₀ → 0 < R₁ → ∃ g, IsRadialCut r₀ R₁ M g := by
  obtain ⟨M, hM0, hM⟩ := smoothTransition_deriv_bound
  refine ⟨4 * M, by positivity, fun r₀ R₁ h0 h1 => ?_⟩
  set τ := Real.smoothTransition with hτ
  have hs : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  refine ⟨fun r => τ (r / r₀ - 1) * τ (2 - r / R₁), ?_, fun r => ⟨mul_nonneg
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩,
    fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact (hs.comp ((contDiff_id.div_const r₀).sub contDiff_const)).mul
      (hs.comp (contDiff_const.sub (contDiff_id.div_const R₁)))
  · have h2 : r / r₀ ≤ 1 := (div_le_one h0).2 hr
    simp [hτ, Real.smoothTransition.zero_of_nonpos (show r / r₀ - 1 ≤ 0 by linarith)]
  · have h2 : 2 ≤ r / R₁ := (le_div_iff₀ h1).2 hr
    simp [hτ, Real.smoothTransition.zero_of_nonpos (show 2 - r / R₁ ≤ 0 by linarith)]
  · have h2 : 2 ≤ r / r₀ := (le_div_iff₀ h0).2 hr.1
    have h3 : r / R₁ ≤ 1 := (div_le_one h1).2 hr.2
    simp [hτ, Real.smoothTransition.one_of_one_le (show 1 ≤ r / r₀ - 1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - r / R₁ by linarith)]
  · -- The derivative of the transition vanishes to the right of one and to the left of zero.
    have k1 : ∀ t > 1, deriv τ t = 0 := fun t ht => by
      have : τ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [lt_mem_nhds ht] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq, deriv_const]
    have k2 : ∀ t < 0, deriv τ t = 0 := fun t ht => by
      have : τ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [gt_mem_nhds ht] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq, deriv_const]
    have hd : ∀ t, HasDerivAt τ (deriv τ t) t := fun t =>
      (hs.differentiable (by simp) t).hasDerivAt
    have d1 := (hd (r / r₀ - 1)).comp r (((hasDerivAt_id r).div_const r₀).sub_const 1)
    have d2 := (hd (2 - r / R₁)).comp r (((hasDerivAt_id r).div_const R₁).const_sub 2)
    have d3 := (d1.mul d2).deriv
    change deriv (fun r => τ (r / r₀ - 1) * τ (2 - r / R₁)) r = _ at d3
    rw [d3]
    have b1 : |deriv τ (r / r₀ - 1) * (1 / r₀)| ≤ 2 * M / r := by
      by_cases hc : r / r₀ - 1 > 1
      · rw [k1 _ hc, zero_mul, abs_zero]
        positivity
      · have h2 : r ≤ 2 * r₀ := (div_le_iff₀ h0).1 (by linarith)
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / r₀)]
        calc _ ≤ M * (2 / r) := by
              refine mul_le_mul (hM _) ?_ (by positivity) hM0
              rw [div_le_div_iff₀ h0 hr]
              linarith
          _ = _ := by ring
    have b2 : |deriv τ (2 - r / R₁) * -(1 / R₁)| ≤ 2 * M / r := by
      by_cases hc : 2 - r / R₁ < 0
      · rw [k2 _ hc, zero_mul, abs_zero]
        positivity
      · have h2 : r ≤ 2 * R₁ := (div_le_iff₀ h1).1 (by linarith)
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / R₁)]
        calc _ ≤ M * (2 / r) := by
              refine mul_le_mul (hM _) ?_ (by positivity) hM0
              rw [div_le_div_iff₀ h1 hr]
              linarith
          _ = _ := by ring
    have c1 : ∀ t, |τ t| ≤ 1 := fun t => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    simp only [Function.comp_apply, id_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    rw [abs_mul] at b1 b2
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul b1 (c1 _) (abs_nonneg _) (by positivity))
      (mul_le_mul (c1 _) b2 (by positivity) zero_le_one)).trans_eq (by ring)

/-! ### The configurations of order one with a direction in a ball -/

/-- The configurations `τ y` with `1 ≤ τ ≤ 3/2`, where `y` lies in a ball and the distance of the
other electrons from the origin is one in `y`. -/
def conePatch (j : Fin n) (X₀ : Config n) (δ : ℝ) : Set (Config n) :=
  (fun p : ℝ × Config n => p.1 • p.2) ''
    (Icc 1 (3 / 2) ×ˢ ({y | ‖others j y‖ = 1} ∩ closedBall X₀ δ))

variable {δ c : ℝ}

lemma isCompact_section (δ : ℝ) : IsCompact ({y | ‖others j y‖ = 1} ∩ closedBall X₀ δ) :=
  (isCompact_closedBall X₀ δ).inter_left
    (isClosed_singleton.preimage (continuous_others (j := j)).norm)

lemma isCompact_conePatch (δ : ℝ) : IsCompact (conePatch j X₀ δ) :=
  (isCompact_Icc.prod (isCompact_section δ)).image (by fun_prop)

/-- The distance of electron `j` in the ball. -/
lemma abs_norm_pos_sub_one_le (hX : ‖pos X₀ j‖ = 1) {y : Config n} (hy : y ∈ closedBall X₀ δ) :
    |‖pos y j‖ - 1| ≤ δ := by
  rw [← hX]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← pos_sub]
  refine le_trans ?_ (mem_closedBall_iff_norm.1 hy)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq_others (j := j) (y - X₀)]
  nlinarith [sq_nonneg ‖others j (y - X₀)‖]

lemma isPatch_conePatch (hX : ‖pos X₀ j‖ = 1) (hδ : δ ≤ 1 / 20)
    (hsep : ∀ y ∈ closedBall X₀ δ, ‖others j y‖ = 1 → ∀ i, i ≠ j → c < ‖pos y i‖ ∧
      ∀ k, k ≠ j → k ≠ i → c < ‖pos y i - pos y k‖) : IsPatch j c (conePatch j X₀ δ) := by
  have h1 : ∀ x ∈ conePatch j X₀ δ, ∃ τ ∈ Icc (1 : ℝ) (3 / 2), ∃ y ∈ closedBall X₀ δ,
      ‖others j y‖ = 1 ∧ x = τ • y ∧ ‖others j x‖ = τ ∧ ‖pos x j‖ = τ * ‖pos y j‖ := by
    rintro _ ⟨⟨τ, y⟩, ⟨hτ, hy1, hy2⟩, rfl⟩
    have h0 : 0 ≤ τ := by linarith [hτ.1]
    refine ⟨τ, hτ, y, hy2, hy1, rfl, ?_, ?_⟩
    · rw [others_smul, norm_smul, Real.norm_of_nonneg h0, show ‖others j y‖ = 1 from hy1, mul_one]
    · rw [pos_smul, norm_smul, Real.norm_of_nonneg h0]
  refine ⟨isCompact_conePatch δ, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx i hi => ?_⟩
  all_goals obtain ⟨τ, ⟨t1, t2⟩, y, hy, hy1, rfl, h2, h3⟩ := h1 x hx
  · rw [h2]
    linarith
  · rw [h2]
    linarith
  · rw [h3]
    have := abs_le.1 (abs_norm_pos_sub_one_le hX hy)
    nlinarith
  · rw [h3]
    have := abs_le.1 (abs_norm_pos_sub_one_le hX hy)
    nlinarith
  · have h0 : 0 < τ := by linarith
    obtain ⟨h4, h5⟩ := hsep y hy hy1 i hi
    rw [h2, mul_comm]
    refine ⟨?_, fun k hk hki => ?_⟩
    · rw [pos_smul, norm_smul, Real.norm_of_nonneg h0.le]
      exact mul_lt_mul_of_pos_left h4 h0
    · rw [pos_smul, pos_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg h0.le]
      exact mul_lt_mul_of_pos_left (h5 k hk hki) h0

lemma norm_others_fastDirection {x : Config n} (hr : 0 < ‖others j x‖) :
    ‖others j (fastDirection j q x)‖ = 1 := by
  rw [fastDirection, others_smul, others_rescale, one_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hr.ne']

lemma norm_pos_fastDirection (hq : 0 ≤ q) (x : Config n) :
    ‖pos (fastDirection j q x) j‖ = q * ‖pos x j‖ / ‖others j x‖ := by
  rw [fastDirection, pos_smul, pos_rescale_self, norm_smul, norm_smul, norm_inv, norm_norm,
    Real.norm_of_nonneg hq]
  ring

/-- A configuration from its direction and the distance of the others. -/
lemma rescale_fastDirection (hq : 0 < q) {x : Config n} (hr : 0 < ‖others j x‖) :
    rescale j ‖others j x‖ (‖others j x‖ / q) (fastDirection j q x) = x := by
  rw [fastDirection, ← rescale_same (j := j), rescale_rescale, rescale_rescale,
    mul_inv_cancel₀ hr.ne', mul_one, div_mul_eq_mul_div, mul_inv_cancel₀ hr.ne', one_div,
    inv_mul_cancel₀ hq.ne', rescale_one]

/-- A configuration with its direction in the ball lies in the patch at the right scale. -/
lemma mem_image_conePatch (hq : 0 < q) {S : ℝ} (hS : 0 < S) {x : Config n}
    (h1 : q * S ≤ ‖others j x‖) (h2 : ‖others j x‖ ≤ 3 / 2 * (q * S))
    (hx : fastDirection j q x ∈ closedBall X₀ δ) :
    x ∈ rescale j (q * S) S '' conePatch j X₀ δ := by
  have h0 : 0 < q * S := by positivity
  have hr : 0 < ‖others j x‖ := h0.trans_le h1
  refine ⟨(‖others j x‖ / (q * S)) • fastDirection j q x, ⟨(‖others j x‖ / (q * S),
    fastDirection j q x), ⟨⟨(one_le_div h0).2 h1, (div_le_iff₀ h0).2 h2⟩,
      norm_others_fastDirection hr, hx⟩, rfl⟩, ?_⟩
  rw [← rescale_same (j := j), rescale_rescale]
  conv_rhs => rw [← rescale_fastDirection (j := j) hq hr]
  congr 1 <;> field_simp

end MolecularGround
