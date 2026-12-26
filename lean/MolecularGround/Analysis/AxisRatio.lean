module

public import MolecularGround.Analysis.SymmetricWords

/-!
# The complex reflection of a line and a null vector

Let `𝓐` be a frame whose vector `n` is the axis, and let `𝓕` be another frame. The complex
reflection with the parameter `z = axisRatio 𝓐 𝓕` fixes the coordinate `ζ · y` of `𝓕` and takes
`t` to `-t + p ζ · y` (`Frame.axisRatio_spec`). The conjugate null vector has the parameter
`1 / conj z`, and `|z| ≠ 1` if the axis is not perpendicular to the normal vector of `𝓕`
(`Frame.axisRatio_zpow_ne`).
-/

@[expose] public noncomputable section

namespace MolecularGround

namespace Frame

variable (𝓐 𝓕 : Frame)

/-- The frame with the conjugate null vector. -/
def conj : Frame where
  e := 𝓕.e
  f := -𝓕.f
  n := 𝓕.n
  norm_e := 𝓕.norm_e
  norm_f := by rw [norm_neg, 𝓕.norm_f]
  norm_n := 𝓕.norm_n
  inner_ef := by rw [inner_neg_right, 𝓕.inner_ef, neg_zero]
  inner_en := 𝓕.inner_en
  inner_fn := by rw [inner_neg_left, 𝓕.inner_fn, neg_zero]

/-- The parameter of the complex reflection that fixes `ζ · y`. -/
def axisRatio : ℂ :=
  (𝓕.ξ 𝓐.e + Complex.I * 𝓕.ξ 𝓐.f) / (𝓕.ξ 𝓐.e - Complex.I * 𝓕.ξ 𝓐.f)

/-- A linear form in the coordinates of a frame. -/
lemma linearForm_eq (v : Fin 3 → ℂ) (y : R3) : linearForm v y =
    (linearForm v 𝓐.e - Complex.I * linearForm v 𝓐.f) / 2 * 𝓐.ξ y +
      (linearForm v 𝓐.e + Complex.I * linearForm v 𝓐.f) / 2 * 𝓐.η y +
        linearForm v 𝓐.n * 𝓐.t y := by
  have h1 : y = inner ℝ 𝓐.e y • 𝓐.e + inner ℝ 𝓐.f y • 𝓐.f + inner ℝ 𝓐.n y • 𝓐.n := by
    conv_lhs => rw [← 𝓐.basis.sum_repr y]
    simp [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, 𝓐.basis_apply]
  have hadd : ∀ x y : R3, linearForm v (x + y) = linearForm v x + linearForm v y := fun x y => by
    simp [linearForm, mul_add, Finset.sum_add_distrib]
  conv_lhs => rw [h1, hadd, hadd, linearForm_smul, linearForm_smul, linearForm_smul]
  rw [ξ_eq, η_eq, t_eq]
  linear_combination ((inner ℝ 𝓐.f y : ℂ) * linearForm v 𝓐.f) * Complex.I_sq

/-- `ζ` is a null vector, and it is perpendicular to `n`. -/
lemma sum_ξ_sq : 𝓕.ξ 𝓐.e ^ 2 + 𝓕.ξ 𝓐.f ^ 2 + 𝓕.ξ 𝓐.n ^ 2 = 0 ∧
    𝓕.ξ 𝓐.e * 𝓕.t 𝓐.e + 𝓕.ξ 𝓐.f * 𝓕.t 𝓐.f + 𝓕.ξ 𝓐.n * 𝓕.t 𝓐.n = 0 := by
  have key : ∀ x y : R3, inner ℝ x 𝓐.e * inner ℝ y 𝓐.e + inner ℝ x 𝓐.f * inner ℝ y 𝓐.f +
      inner ℝ x 𝓐.n * inner ℝ y 𝓐.n = inner ℝ x y := fun x y => by
    have h := 𝓐.basis.sum_inner_mul_inner x y
    simp only [Fin.sum_univ_three, 𝓐.basis_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    rw [← h, real_inner_comm y 𝓐.e, real_inner_comm y 𝓐.f, real_inner_comm y 𝓐.n]
  have key' : ∀ x y : R3, (inner ℝ x 𝓐.e : ℂ) * inner ℝ y 𝓐.e + inner ℝ x 𝓐.f * inner ℝ y 𝓐.f +
      inner ℝ x 𝓐.n * inner ℝ y 𝓐.n = (inner ℝ x y : ℝ) := fun x y => by
    exact_mod_cast key x y
  have h1 := key' 𝓕.e 𝓕.e
  have h2 := key' 𝓕.f 𝓕.f
  have h3 := key' 𝓕.e 𝓕.f
  have h4 := key' 𝓕.e 𝓕.n
  have h5 := key' 𝓕.f 𝓕.n
  rw [real_inner_self_eq_norm_sq, 𝓕.norm_e] at h1
  rw [real_inner_self_eq_norm_sq, 𝓕.norm_f] at h2
  rw [𝓕.inner_ef] at h3
  rw [𝓕.inner_en] at h4
  rw [𝓕.inner_fn] at h5
  push_cast at h1 h2 h3 h4 h5
  simp only [ξ_eq, t_eq]
  constructor
  · linear_combination h1 - h2 + 2 * Complex.I * h3 + ((inner ℝ 𝓕.f 𝓐.e : ℂ) ^ 2 +
      (inner ℝ 𝓕.f 𝓐.f : ℂ) ^ 2 + (inner ℝ 𝓕.f 𝓐.n : ℂ) ^ 2) * Complex.I_sq
  · linear_combination h4 + Complex.I * h5

variable {𝓐 𝓕}

lemma axis_ne_zero (h : 𝓕.ξ 𝓐.n ≠ 0) : 𝓕.ξ 𝓐.e + Complex.I * 𝓕.ξ 𝓐.f ≠ 0 ∧
    𝓕.ξ 𝓐.e - Complex.I * 𝓕.ξ 𝓐.f ≠ 0 := by
  have h1 : (𝓕.ξ 𝓐.e + Complex.I * 𝓕.ξ 𝓐.f) * (𝓕.ξ 𝓐.e - Complex.I * 𝓕.ξ 𝓐.f) =
      -𝓕.ξ 𝓐.n ^ 2 := by
    linear_combination (sum_ξ_sq 𝓐 𝓕).1 - 𝓕.ξ 𝓐.f ^ 2 * Complex.I_sq
  exact mul_ne_zero_iff.1 (h1 ▸ neg_ne_zero.2 (pow_ne_zero 2 h))

/-- **The complex reflection fixes `ζ · y` and takes `t` to `-t + p ζ · y`.** -/
theorem axisRatio_spec (h : 𝓕.ξ 𝓐.n ≠ 0) : axisRatio 𝓐 𝓕 ≠ 0 ∧
    IsAxisForm 𝓐 (axisRatio 𝓐 𝓕) 𝓕.ζ ∧ ∃ p, IsAxisNormal 𝓐 𝓕 (axisRatio 𝓐 𝓕) p := by
  obtain ⟨h1, h2⟩ := axis_ne_zero h
  obtain ⟨h3, h4⟩ := sum_ξ_sq 𝓐 𝓕
  refine ⟨div_ne_zero h1 h2, ⟨(𝓕.ξ 𝓐.e - Complex.I * 𝓕.ξ 𝓐.f) / 2, 𝓕.ξ 𝓐.n, fun y => ?_⟩,
    2 * 𝓕.t 𝓐.n / 𝓕.ξ 𝓐.n, _, _, _, fun y => 𝓐.linearForm_eq _ y, fun y => ?_⟩
  · refine (𝓐.linearForm_eq 𝓕.ζ y).trans ?_
    rw [axisRatio, div_mul_div_cancel₀' h2]
    rfl
  · have h5 : 𝓕.ξ y = _ := 𝓐.linearForm_eq 𝓕.ζ y
    have h6 : 𝓕.t y = _ := 𝓐.linearForm_eq _ y
    rw [h5, h6, axisRatio]
    change _ = 2 * 𝓕.t 𝓐.n / 𝓕.ξ 𝓐.n * ((𝓕.ξ 𝓐.e - Complex.I * 𝓕.ξ 𝓐.f) / 2 * 𝓐.ξ y +
      (𝓕.ξ 𝓐.e + Complex.I * 𝓕.ξ 𝓐.f) / 2 * 𝓐.η y + 𝓕.ξ 𝓐.n * 𝓐.t y) -
      ((𝓕.t 𝓐.e - Complex.I * 𝓕.t 𝓐.f) / 2 * 𝓐.ξ y +
        (𝓕.t 𝓐.e + Complex.I * 𝓕.t 𝓐.f) / 2 * 𝓐.η y + 𝓕.t 𝓐.n * 𝓐.t y)
    change (𝓕.t 𝓐.e - Complex.I * 𝓕.t 𝓐.f) / 2 * _ +
      (𝓕.t 𝓐.e + Complex.I * 𝓕.t 𝓐.f) / 2 * _ + 𝓕.t 𝓐.n * _ = _
    set P := 𝓕.ξ 𝓐.e + Complex.I * 𝓕.ξ 𝓐.f with hP
    set Q := 𝓕.ξ 𝓐.e - Complex.I * 𝓕.ξ 𝓐.f with hQ
    have h7 : P * Q = -𝓕.ξ 𝓐.n ^ 2 := by
      linear_combination h3 - 𝓕.ξ 𝓐.f ^ 2 * Complex.I_sq
    have h8 : (𝓕.t 𝓐.e - Complex.I * 𝓕.t 𝓐.f) * P + (𝓕.t 𝓐.e + Complex.I * 𝓕.t 𝓐.f) * Q =
        -(2 * 𝓕.ξ 𝓐.n * 𝓕.t 𝓐.n) := by
      linear_combination 2 * h4 - 2 * 𝓕.t 𝓐.f * 𝓕.ξ 𝓐.f * Complex.I_sq
    have h9 : (𝓕.t 𝓐.e - Complex.I * 𝓕.t 𝓐.f) / 2 * (P / Q) =
        𝓕.t 𝓐.n / 𝓕.ξ 𝓐.n * P - (𝓕.t 𝓐.e + Complex.I * 𝓕.t 𝓐.f) / 2 := by
      field_simp
      linear_combination 𝓕.ξ 𝓐.n * h8 - 2 * 𝓕.t 𝓐.n * h7
    have h10 : (𝓕.t 𝓐.e + Complex.I * 𝓕.t 𝓐.f) / 2 * (P / Q)⁻¹ =
        𝓕.t 𝓐.n / 𝓕.ξ 𝓐.n * Q - (𝓕.t 𝓐.e - Complex.I * 𝓕.t 𝓐.f) / 2 := by
      field_simp
      linear_combination 𝓕.ξ 𝓐.n * h8 - 2 * 𝓕.t 𝓐.n * h7
    have h11 : 𝓕.t 𝓐.n / 𝓕.ξ 𝓐.n * 𝓕.ξ 𝓐.n = 𝓕.t 𝓐.n := div_mul_cancel₀ _ h
    linear_combination 𝓐.η y * h9 + 𝓐.ξ y * h10 - 2 * 𝓐.t y * h11

lemma ξ_conj (y : R3) : 𝓕.conj.ξ y = starRingEnd ℂ (𝓕.ξ y) := by
  rw [ξ_eq, ξ_eq]
  simp [conj, inner_neg_left]

/-- **The two null vectors have different parameters.** -/
theorem axisRatio_zpow_ne (h : 𝓕.ξ 𝓐.n ≠ 0) (h' : 𝓕.t 𝓐.n ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    axisRatio 𝓐 𝓕 ^ m ≠ axisRatio 𝓐 𝓕.conj ^ m := by
  intro h0
  obtain ⟨h1, h2⟩ := axis_ne_zero h
  obtain ⟨h3, h4⟩ := sum_ξ_sq 𝓐 𝓕
  have ht : ∀ y, starRingEnd ℂ (𝓕.t y) = 𝓕.t y := fun y => by
    rw [t_eq]; exact Complex.conj_ofReal _
  set P := 𝓕.ξ 𝓐.e + Complex.I * 𝓕.ξ 𝓐.f with hP
  set Q := 𝓕.ξ 𝓐.e - Complex.I * 𝓕.ξ 𝓐.f with hQ
  have h5 : axisRatio 𝓐 𝓕.conj = starRingEnd ℂ Q / starRingEnd ℂ P := by
    rw [axisRatio, ξ_conj, ξ_conj, hP, hQ]
    simp only [map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf
  have h6 : ‖P‖ = ‖Q‖ := by
    have hP0 := norm_pos_iff.2 h1
    have hQ0 := norm_pos_iff.2 h2
    have h7 := congrArg norm h0
    rw [h5, axisRatio, norm_zpow, norm_zpow, norm_div, norm_div, RCLike.norm_conj,
      RCLike.norm_conj, ← inv_div ‖P‖ ‖Q‖, inv_zpow] at h7
    have h8 : 0 < (‖P‖ / ‖Q‖) ^ m := zpow_pos (div_pos hP0 hQ0) m
    have h9 : (‖P‖ / ‖Q‖) ^ m = 1 := by
      have h10 : (‖P‖ / ‖Q‖) ^ m * (‖P‖ / ‖Q‖) ^ m = 1 := by
        nth_rewrite 1 [h7]
        exact inv_mul_cancel₀ h8.ne'
      nlinarith
    by_contra h10
    exact hm ((zpow_eq_one_iff_right₀ (div_pos hP0 hQ0).le fun h11 =>
      h10 ((div_eq_one_iff_eq hQ0.ne').1 h11)).1 h9)
  have h7 : P * starRingEnd ℂ P = Q * starRingEnd ℂ Q := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      h6]
  set T := 𝓕.t 𝓐.e + Complex.I * 𝓕.t 𝓐.f with hT
  have hT' : starRingEnd ℂ T = 𝓕.t 𝓐.e - Complex.I * 𝓕.t 𝓐.f := by
    rw [hT, map_add, map_mul, ht, ht, Complex.conj_I]
    ring
  have h8 : P * Q = -𝓕.ξ 𝓐.n ^ 2 := by
    linear_combination h3 - 𝓕.ξ 𝓐.f ^ 2 * Complex.I_sq
  have h9 : starRingEnd ℂ T * P + T * Q = -(2 * 𝓕.ξ 𝓐.n * 𝓕.t 𝓐.n) := by
    rw [hT']
    linear_combination 2 * h4 - 2 * 𝓕.t 𝓐.f * 𝓕.ξ 𝓐.f * Complex.I_sq
  have h8' := congrArg (starRingEnd ℂ) h8
  have h9' := congrArg (starRingEnd ℂ) h9
  simp only [map_add, map_mul, map_neg, map_pow, ht, Complex.conj_conj, map_ofNat] at h8' h9'
  have h10 : (𝓕.ξ 𝓐.n * starRingEnd ℂ (𝓕.ξ 𝓐.n) + P * starRingEnd ℂ P) *
      (𝓕.ξ 𝓐.n * starRingEnd ℂ (𝓕.ξ 𝓐.n) * 𝓕.t 𝓐.n ^ 2) = 0 := by
    linear_combination 𝓕.ξ 𝓐.n * 𝓕.t 𝓐.n / 2 * (-(T * starRingEnd ℂ P) * h7 -
      starRingEnd ℂ P * starRingEnd ℂ Q * h9 + 2 * 𝓕.ξ 𝓐.n * 𝓕.t 𝓐.n * h8' +
      P * starRingEnd ℂ P * h9')
  have h11 : 𝓕.ξ 𝓐.n * starRingEnd ℂ (𝓕.ξ 𝓐.n) + P * starRingEnd ℂ P ≠ 0 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (add_pos (Complex.normSq_pos.2 h) (Complex.normSq_pos.2 h1)).ne'
  exact (mul_ne_zero h11 (mul_ne_zero (mul_ne_zero h ((map_ne_zero _).2 h)) (pow_ne_zero 2 h')))
    h10

end Frame

end MolecularGround
