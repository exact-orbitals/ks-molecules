module

public import MolecularGround.Analysis.Slices

/-!
# Test functions with a pole

In three dimensions and for small `ε > 0` the function `φ = pole c R τ ε` is smooth, has support in
the ball of radius `R` around `c`, and is close to `1/|x - c|` times a cutoff. Up to an error of the
order `ε² (|x - c|² + ε²)^(-5/2)`, `Δφ` is at least `K φ`, with `K` as large as needed
(`exists_le_laplacian_pole`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

section Radial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Laplacian of a function of `|x - c|²`. -/
lemma laplacian_radial {f f₁ f₂ : ℝ → ℝ} {c : EuclideanSpace ℝ ι}
    (h1 : ∀ s, 0 ≤ s → HasDerivAt f (f₁ s) s) (h2 : ∀ s, 0 ≤ s → HasDerivAt f₁ (f₂ s) s)
    (hf : ContDiff ℝ ∞ fun x => f (‖x - c‖ ^ 2)) (x : EuclideanSpace ℝ ι) :
    Δ (fun x => f (‖x - c‖ ^ 2)) x =
      4 * ‖x - c‖ ^ 2 * f₂ (‖x - c‖ ^ 2) + 2 * Fintype.card ι * f₁ (‖x - c‖ ^ 2) := by
  have h3 : ∀ x : EuclideanSpace ℝ ι, HasFDerivAt (fun x => ‖x - c‖ ^ 2)
      (2 • innerSL ℝ (x - c)) x := fun x => ((hasFDerivAt_id x).sub_const c).norm_sq
  have h4 : ∀ (g g' : ℝ → ℝ), (∀ s, 0 ≤ s → HasDerivAt g (g' s) s) → ∀ i,
      partialDeriv i (fun x => g (‖x - c‖ ^ 2)) = fun x => g' (‖x - c‖ ^ 2) * (2 * (x - c) i) := by
    intro g g' hg i
    ext x
    have h5 := (hg _ (sq_nonneg ‖x - c‖)).comp_hasFDerivAt x (h3 x)
    rw [partialDeriv]
    refine (congrFun (congrArg DFunLike.coe h5.fderiv) _).trans ?_
    simp [EuclideanSpace.inner_single_right]
  rw [laplacian_eq_sum_partialDeriv hf]
  have h6 : ∀ i, partialDeriv i (partialDeriv i fun x => f (‖x - c‖ ^ 2)) x =
      4 * f₂ (‖x - c‖ ^ 2) * (x - c) i ^ 2 + 2 * f₁ (‖x - c‖ ^ 2) := fun i => by
    have h7 : HasFDerivAt (fun x : EuclideanSpace ℝ ι => 2 * (x - c) i)
        ((2 : ℝ) • (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x - c)).comp x
        ((hasFDerivAt_id x).sub_const c)).const_mul 2
    have h8 := (h2 _ (sq_nonneg ‖x - c‖)).comp_hasFDerivAt x (h3 x)
    have h9 := partialDeriv_mul h8.differentiableAt h7.differentiableAt i
    rw [h4 f f₁ h1 i]
    refine h9.trans ?_
    have h10 : partialDeriv i (f₁ ∘ fun x => ‖x - c‖ ^ 2) x = _ := congrFun (h4 f₁ f₂ h2 i) x
    rw [h10, partialDeriv, h7.fderiv]
    simp
    ring
  simp only [h6, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, EuclideanSpace.norm_sq_eq (x - c), Real.norm_eq_abs, sq_abs]
  ring

end Radial

/-! ## The function `exp(-1/t)` -/

/-- The first derivative of `exp(-1/t)`. -/
def glue₁ (t : ℝ) : ℝ := t⁻¹ ^ 2 * expNegInvGlue t

/-- The second derivative of `exp(-1/t)`. -/
def glue₂ (t : ℝ) : ℝ := t⁻¹ ^ 2 * (t⁻¹ ^ 2 - 2 * t⁻¹) * expNegInvGlue t

lemma hasDerivAt_glue (t : ℝ) : HasDerivAt expNegInvGlue (glue₁ t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  simpa [glue₁] using h

lemma hasDerivAt_glue₁ (t : ℝ) : HasDerivAt glue₁ (glue₂ t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) t
  have e1 : (fun x => (Polynomial.X ^ 2 : Polynomial ℝ).eval x⁻¹ * expNegInvGlue x) = glue₁ :=
    funext fun x => by simp [glue₁]
  rw [e1] at h
  convert h using 1
  simp only [glue₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.derivative_X_pow]
  norm_num

lemma continuous_glue₁ : Continuous glue₁ := by
  have h := expNegInvGlue.continuous_polynomial_eval_inv_mul (Polynomial.X ^ 2)
  exact h.congr fun x => by simp [glue₁]

lemma continuous_glue₂ : Continuous glue₂ := by
  have h := expNegInvGlue.continuous_polynomial_eval_inv_mul
    (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 2 * Polynomial.X))
  exact h.congr fun x => by simp [glue₂]

lemma glue_of_nonpos {t : ℝ} (ht : t ≤ 0) : expNegInvGlue t = 0 ∧ glue₁ t = 0 ∧ glue₂ t = 0 := by
  have h := expNegInvGlue.zero_of_nonpos ht
  exact ⟨h, by rw [glue₁, h, mul_zero], by rw [glue₂, h, mul_zero]⟩

/-- Near its zeros the function `exp(-1/t)` is small against its second derivative. -/
lemma glue_le_glue₂ {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (ht : t ≤ δ) :
    1 / 2 * δ⁻¹ ^ 4 * expNegInvGlue t ≤ glue₂ t := by
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨h1, _, h2⟩ := glue_of_nonpos h0
    rw [h1, h2, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ (expNegInvGlue.nonneg t)
    have h1 : δ⁻¹ ≤ t⁻¹ := inv_anti₀ h0 ht
    have h2 : 4 ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ]
      linarith
    have h3 : δ⁻¹ ^ 4 ≤ t⁻¹ ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    nlinarith [mul_nonneg (sq_nonneg t⁻¹) (mul_nonneg (by linarith : 0 ≤ t⁻¹)
      (by linarith : 0 ≤ t⁻¹ - 4))]

/-! ## The cutoff in the other electrons -/

section Cutoff

variable {ι : Type*} [Fintype ι]

/-- A cutoff around the point `c`. -/
def bump (c : EuclideanSpace ℝ ι) (ρ : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  expNegInvGlue (ρ - ‖y - c‖ ^ 2)

lemma bump_nonneg (c : EuclideanSpace ℝ ι) (ρ : ℝ) (y : EuclideanSpace ℝ ι) : 0 ≤ bump c ρ y :=
  expNegInvGlue.nonneg _

lemma isTest_bump (c : EuclideanSpace ℝ ι) {ρ : ℝ} (hρ : 0 < ρ) : IsTest (bump c ρ) := by
  refine ⟨expNegInvGlue.contDiff.comp (contDiff_const.sub
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (ρ + 1))
    fun y hy => ?_
  have h1 : ‖y - c‖ ^ 2 < ρ := by
    by_contra! h2
    exact hy (expNegInvGlue.zero_of_nonpos (by linarith))
  rw [mem_closedBall_iff_norm]
  nlinarith [norm_nonneg (y - c)]

/-- The Laplacian of the cutoff is bounded from below by the cutoff. -/
lemma exists_le_laplacian_bump [DecidableEq ι] (c : EuclideanSpace ℝ ι) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4) : ∃ C, 0 ≤ C ∧ ∀ y, -(C * bump c ρ y) ≤ Δ (bump c ρ) y := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d ^ 2 / ρ + 2 * d * (2 / ρ) ^ 2, by positivity, fun y => ?_⟩
  have h1 : ∀ s, HasDerivAt (fun s => expNegInvGlue (ρ - s)) (-glue₁ (ρ - s)) s := fun s => by
    simpa using (hasDerivAt_glue (ρ - s)).comp_const_sub ρ s
  have h2 : ∀ s, HasDerivAt (fun s => -glue₁ (ρ - s)) (glue₂ (ρ - s)) s := fun s =>
    ((hasDerivAt_glue₁ (ρ - s)).comp_const_sub ρ s).fun_neg.congr_deriv (neg_neg _)
  have h3 := laplacian_radial (c := c) (fun s _ => h1 s) (fun s _ => h2 s)
    (isTest_bump c hρ).smooth y
  change Δ (bump c ρ) y = _ at h3
  rw [h3, bump]
  set t := ρ - ‖y - c‖ ^ 2 with ht
  have hs : ‖y - c‖ ^ 2 = ρ - t := by rw [ht]; ring
  have htρ : t ≤ ρ := by rw [ht]; linarith [sq_nonneg ‖y - c‖]
  rw [hs]
  change _ ≤ 4 * (ρ - t) * glue₂ t + 2 * d * -glue₁ t
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨e1, e2, e3⟩ := glue_of_nonpos h0
    rw [e1, e2, e3]
    simp
  · have h4 : 4 ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) h0]
      linarith
    rw [glue₁, glue₂]
    have h5 : -(d ^ 2 / ρ + 2 * d * (2 / ρ) ^ 2) ≤
        4 * (ρ - t) * (t⁻¹ ^ 2 * (t⁻¹ ^ 2 - 2 * t⁻¹)) - 2 * d * t⁻¹ ^ 2 := by
      have h6 : 1 / 2 * t⁻¹ ^ 4 ≤ t⁻¹ ^ 2 * (t⁻¹ ^ 2 - 2 * t⁻¹) := by
        nlinarith [mul_nonneg (sq_nonneg t⁻¹) (mul_nonneg (by linarith : 0 ≤ t⁻¹)
          (by linarith : 0 ≤ t⁻¹ - 4))]
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 4 * (ρ - t))
      rcases le_or_gt t (ρ / 2) with h8 | h8
      · have h9 : ρ * t⁻¹ ^ 4 ≤ 4 * (ρ - t) * (1 / 2 * t⁻¹ ^ 4) := by
          nlinarith [pow_nonneg (by linarith : 0 ≤ t⁻¹) 4]
        have h10 : -(d ^ 2 / ρ) ≤ ρ * t⁻¹ ^ 4 - 2 * d * t⁻¹ ^ 2 := by
          have : ρ * t⁻¹ ^ 4 - 2 * d * t⁻¹ ^ 2 + d ^ 2 / ρ = (ρ * t⁻¹ ^ 2 - d) ^ 2 / ρ := by
            field_simp
            ring
          have : 0 ≤ (ρ * t⁻¹ ^ 2 - d) ^ 2 / ρ := by positivity
          linarith
        have : 0 ≤ 2 * d * (2 / ρ) ^ 2 := by positivity
        linarith
      · have h9 : t⁻¹ ≤ 2 / ρ := by
          rw [inv_le_comm₀ h0 (by positivity), inv_div]
          exact h8.le
        have h10 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h9 2)
          (by positivity : 0 ≤ 2 * d)
        have h11 : 0 ≤ 4 * (ρ - t) * (1 / 2 * t⁻¹ ^ 4) := mul_nonneg (by linarith) (by positivity)
        have : 0 ≤ d ^ 2 / ρ := by positivity
        linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (expNegInvGlue.nonneg t)
    linarith

end Cutoff

/-! ## The pole -/

section Pole

variable {ι : Type*} [Fintype ι] {c : EuclideanSpace ℝ ι} {R τ ε : ℝ}

/-- The function `1/σ` times a cutoff at `σ = R`, for `σ = √(ε² + |x - c|²)`. -/
def pole (c : EuclideanSpace ℝ ι) (R τ ε : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (√(ε ^ 2 + ‖x - c‖ ^ 2))⁻¹ * expNegInvGlue ((R - √(ε ^ 2 + ‖x - c‖ ^ 2)) / τ)

lemma pole_nonneg (x : EuclideanSpace ℝ ι) : 0 ≤ pole c R τ ε x :=
  mul_nonneg (by positivity) (expNegInvGlue.nonneg _)

lemma pole_eq_zero (hτ : 0 < τ) {x : EuclideanSpace ℝ ι} (hx : R ≤ ‖x - c‖) :
    pole c R τ ε x = 0 := by
  have h1 : ‖x - c‖ ≤ √(ε ^ 2 + ‖x - c‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  rw [pole, expNegInvGlue.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le

lemma pole_pos (hτ : 0 < τ) (hε : 0 < ε) {x : EuclideanSpace ℝ ι}
    (hx : √(ε ^ 2 + ‖x - c‖ ^ 2) < R) : 0 < pole c R τ ε x :=
  mul_pos (by positivity) (expNegInvGlue.pos_of_pos (div_pos (by linarith) hτ))

lemma pole_anti (hτ : 0 < τ) (hε : 0 < ε) {ε' : ℝ} (h : ε ≤ ε') (x : EuclideanSpace ℝ ι) :
    pole c R τ ε' x ≤ pole c R τ ε x := by
  have h1 : √(ε ^ 2 + ‖x - c‖ ^ 2) ≤ √(ε' ^ 2 + ‖x - c‖ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  refine mul_le_mul (inv_anti₀ (by positivity) h1) (expNegInvGlue.monotone ?_)
    (expNegInvGlue.nonneg _) (by positivity)
  exact div_le_div_of_nonneg_right (by linarith) hτ.le

lemma isTest_pole (hτ : 0 < τ) (hε : 0 < ε) : IsTest (pole c R τ ε) := by
  have h0 : ∀ x : EuclideanSpace ℝ ι, 0 < ε ^ 2 + ‖x - c‖ ^ 2 := fun x => by positivity
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ ι => √(ε ^ 2 + ‖x - c‖ ^ 2) :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt fun x => (h0 x).ne'
  refine ⟨(h1.inv fun x => (Real.sqrt_pos.2 (h0 x)).ne').mul
    (expNegInvGlue.contDiff.comp ((contDiff_const.sub h1).div_const τ)), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R) fun x hx => ?_
  rw [mem_closedBall_iff_norm]
  by_contra! h
  exact hx (pole_eq_zero hτ h.le)

/-- The Laplacian of the pole in three dimensions. -/
lemma laplacian_pole [DecidableEq ι] (hι : Fintype.card ι = 3) (hτ : 0 < τ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : σ = √(ε ^ 2 + ‖x - c‖ ^ 2)) (ht : t = (R - σ) / τ) :
    Δ (pole c R τ ε) x = τ⁻¹ ^ 2 * glue₂ t / σ - ε ^ 2 * (τ⁻¹ ^ 2 * glue₂ t / σ ^ 3 +
      3 * (τ⁻¹ * glue₁ t) / σ ^ 4 + 3 * expNegInvGlue t / σ ^ 5) := by
  let S : ℝ → ℝ := fun s => √(ε ^ 2 + s)
  let T : ℝ → ℝ := fun s => (R - S s) / τ
  have hS0 : ∀ s, 0 ≤ s → 0 < S s := fun s hs => Real.sqrt_pos.2 (by positivity)
  have hS : ∀ s, 0 ≤ s → HasDerivAt S (1 / (2 * S s)) s := fun s hs => by
    exact ((hasDerivAt_id s).const_add (ε ^ 2)).sqrt (by simp only [id]; positivity)
  have hT : ∀ s, 0 ≤ s → HasDerivAt T (-(1 / (2 * S s)) / τ) s := fun s hs =>
    ((hS s hs).const_sub R).div_const τ
  have h1 : ∀ s, 0 ≤ s → HasDerivAt (fun s => (S s)⁻¹ * expNegInvGlue (T s))
      (-(τ⁻¹ * glue₁ (T s)) / (2 * S s ^ 2) - expNegInvGlue (T s) / (2 * S s ^ 3)) s := by
    intro s hs
    have h0 := (hS0 s hs).ne'
    have d1 : HasDerivAt (fun s => (S s)⁻¹ * expNegInvGlue (T s)) _ s :=
      ((hS s hs).inv h0).mul ((hasDerivAt_glue (T s)).comp s (hT s hs))
    refine d1.congr_deriv ?_
    change -(1 / (2 * S s)) / S s ^ 2 * expNegInvGlue (T s) +
      (S s)⁻¹ * (glue₁ (T s) * (-(1 / (2 * S s)) / τ)) = _
    field_simp
    ring
  have h2 : ∀ s, 0 ≤ s → HasDerivAt
      (fun s => -(τ⁻¹ * glue₁ (T s)) / (2 * S s ^ 2) - expNegInvGlue (T s) / (2 * S s ^ 3))
      (τ⁻¹ ^ 2 * glue₂ (T s) / (4 * S s ^ 3) + 3 * (τ⁻¹ * glue₁ (T s)) / (4 * S s ^ 4) +
        3 * expNegInvGlue (T s) / (4 * S s ^ 5)) s := by
    intro s hs
    have h0 := (hS0 s hs).ne'
    have d1 : HasDerivAt (fun s => -(τ⁻¹ * glue₁ (T s)) / (2 * S s ^ 2)) _ s :=
      (((hasDerivAt_glue₁ (T s)).comp s (hT s hs)).const_mul τ⁻¹).neg.div
        (((hS s hs).pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 h0))
    have d2 : HasDerivAt (fun s => expNegInvGlue (T s) / (2 * S s ^ 3)) _ s :=
      ((hasDerivAt_glue (T s)).comp s (hT s hs)).div
        (((hS s hs).pow 3).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 3 h0))
    refine (d1.sub d2).congr_deriv ?_
    change (-(τ⁻¹ * (glue₂ (T s) * (-(1 / (2 * S s)) / τ))) * (2 * S s ^ 2) -
        -(τ⁻¹ * glue₁ (T s)) * (2 * ((2 : ℕ) * S s ^ (2 - 1) * (1 / (2 * S s))))) /
          (2 * S s ^ 2) ^ 2 -
      (glue₁ (T s) * (-(1 / (2 * S s)) / τ) * (2 * S s ^ 3) -
        expNegInvGlue (T s) * (2 * ((3 : ℕ) * S s ^ (3 - 1) * (1 / (2 * S s))))) /
          (2 * S s ^ 3) ^ 2 = _
    push_cast
    field_simp
    ring
  have h3 := laplacian_radial (c := c) h1 h2 (isTest_pole hτ hε).smooth x
  refine h3.trans ?_
  have h4 : S (‖x - c‖ ^ 2) = σ := hσ.symm
  have h5 : T (‖x - c‖ ^ 2) = t := by rw [ht, ← h4]
  have h6 : ‖x - c‖ ^ 2 = σ ^ 2 - ε ^ 2 := by
    rw [hσ, Real.sq_sqrt (by positivity)]
    ring
  have h7 : σ ≠ 0 := by
    rw [hσ]
    positivity
  rw [h4, h5, h6, hι]
  field_simp
  push_cast
  ring

/-- **The Laplacian of the pole.** For given `K` and `R` there is a cutoff such that
`Δ φ ≥ K φ`, up to the error of the regularized pole. -/
lemma exists_le_laplacian_pole [DecidableEq ι] (hι : Fintype.card ι = 3) (hR : 0 < R) (K : ℝ) :
    ∃ τ > 0, ∃ M, 0 ≤ M ∧ ∀ (c : EuclideanSpace ℝ ι) (ε : ℝ), 0 < ε → ∀ x, x ≠ c →
      K * pole c R τ ε x - M * (if ‖x - c‖ < R then
        ε ^ 2 / (‖x - c‖ * (‖x - c‖ ^ 2 + ε ^ 2) ^ 2) else 0) ≤ Δ (pole c R τ ε) x := by
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : ℝ, 4 * R ≤ τ ∧ K ≤ 1 / 2 * τ ^ 2 * R⁻¹ ^ 4 := by
    have h1 : Tendsto (fun τ : ℝ => 1 / 2 * τ ^ 2 * R⁻¹ ^ 4) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)).atTop_mul_const
        (by positivity)
    exact ((eventually_ge_atTop (4 * R)).and (h1.eventually_ge_atTop K)).exists
  have hτ : 0 < τ := by linarith
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := 0) (b := R / τ)).exists_bound_of_continuousOn
    (expNegInvGlue.contDiff (n := 0)).continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := 0) (b := R / τ)).exists_bound_of_continuousOn
    continuous_glue₁.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := 0) (b := R / τ)).exists_bound_of_continuousOn
    continuous_glue₂.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (R / τ) := ⟨le_rfl, by positivity⟩
  have hB₀' := (norm_nonneg _).trans (hB₀ 0 h0)
  have hB₁' := (norm_nonneg _).trans (hB₁ 0 h0)
  have hB₂' := (norm_nonneg _).trans (hB₂ 0 h0)
  refine ⟨τ, hτ, τ⁻¹ ^ 2 * B₂ * R ^ 2 + 3 * (τ⁻¹ * B₁) * R + 3 * B₀, by positivity,
    fun c ε hε x hx => ?_⟩
  set f := ‖x - c‖ with hf
  have hf0 : 0 < f := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set σ := √(ε ^ 2 + f ^ 2) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ2 : σ ^ 2 = f ^ 2 + ε ^ 2 := by
    rw [hσ, Real.sq_sqrt (by positivity)]
    ring
  have hfσ : f ≤ σ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  set t := (R - σ) / τ with ht
  rw [laplacian_pole hι hτ hε x hσ ht, pole, ← hf, ← hσ, ← ht]
  rcases le_or_gt R σ with h1 | h1
  · obtain ⟨e1, e2, e3⟩ := glue_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le :
      t ≤ 0)
    rw [e1, e2, e3]
    have : 0 ≤ (τ⁻¹ ^ 2 * B₂ * R ^ 2 + 3 * (τ⁻¹ * B₁) * R + 3 * B₀) * (if f < R then
        ε ^ 2 / (f * (f ^ 2 + ε ^ 2) ^ 2) else 0) := by
      split_ifs <;> positivity
    simp only [mul_zero, zero_div, add_zero, sub_zero, zero_sub]
    linarith
  · rw [ite_eq_left (hfσ.trans_lt h1)]
    have ht0 : t ∈ Set.Icc 0 (R / τ) := ⟨div_nonneg (by linarith) hτ.le,
      div_le_div_of_nonneg_right (by linarith) hτ.le⟩
    have g0 := (le_abs_self _).trans (hB₀ t ht0)
    have g1 := (le_abs_self _).trans (hB₁ t ht0)
    have g2 := (le_abs_self _).trans (hB₂ t ht0)
    -- the main term
    have m1 : K * (σ⁻¹ * expNegInvGlue t) ≤ τ⁻¹ ^ 2 * glue₂ t / σ := by
      have h2 := glue_le_glue₂ (δ := R / τ) (by positivity)
        (by rw [div_le_iff₀ hτ]; linarith) ht0.2
      have h3 : K * expNegInvGlue t ≤ τ⁻¹ ^ 2 * glue₂ t := by
        refine (mul_le_mul_of_nonneg_right hτ2 (expNegInvGlue.nonneg t)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (sq_nonneg τ⁻¹))
        field_simp
      calc _ = K * expNegInvGlue t * σ⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    -- the error
    have m2 : ε ^ 2 * (τ⁻¹ ^ 2 * glue₂ t / σ ^ 3 + 3 * (τ⁻¹ * glue₁ t) / σ ^ 4 +
        3 * expNegInvGlue t / σ ^ 5) ≤ (τ⁻¹ ^ 2 * B₂ * R ^ 2 + 3 * (τ⁻¹ * B₁) * R + 3 * B₀) *
          (ε ^ 2 / (f * (f ^ 2 + ε ^ 2) ^ 2)) := by
      have h2 : τ⁻¹ ^ 2 * glue₂ t * σ ^ 2 + 3 * (τ⁻¹ * glue₁ t) * σ + 3 * expNegInvGlue t ≤
          τ⁻¹ ^ 2 * B₂ * R ^ 2 + 3 * (τ⁻¹ * B₁) * R + 3 * B₀ := by gcongr
      have h3 : ε ^ 2 / σ ^ 5 ≤ ε ^ 2 / (f * (f ^ 2 + ε ^ 2) ^ 2) := by
        rw [← hσ2]
        refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
        calc f * (σ ^ 2) ^ 2 ≤ σ * (σ ^ 2) ^ 2 := by gcongr
          _ = σ ^ 5 := by ring
      calc _ = (τ⁻¹ ^ 2 * glue₂ t * σ ^ 2 + 3 * (τ⁻¹ * glue₁ t) * σ + 3 * expNegInvGlue t) *
            (ε ^ 2 / σ ^ 5) := by field_simp
        _ ≤ (τ⁻¹ ^ 2 * B₂ * R ^ 2 + 3 * (τ⁻¹ * B₁) * R + 3 * B₀) * (ε ^ 2 / σ ^ 5) := by gcongr
        _ ≤ _ := by gcongr
    linarith

end Pole

end MolecularGround
