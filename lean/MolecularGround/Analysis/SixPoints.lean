module

public import MolecularGround.MainDefinitions

/-!
# The average of the Coulomb potential over six points

The function `1/|y|` is harmonic off zero. So its value exceeds the average over the six points
`y ± r eᵢ` by at most `25 r⁴ / (|y| (|y|² + r²)²)`. The bound has one side only: the average can be
much larger than `1/|y|`, when one of the six points is close to zero.
-/

open scoped InnerProductSpace

public section

namespace MolecularGround

/-- `(1 + b)^(-1/2)` is at least its Taylor polynomial of order three. -/
private lemma taylor_le {A b : ℝ} (hA : 0 < A) (hb : |b| < 1) :
    (1 - b / 2 + 3 / 8 * b ^ 2 - 5 / 16 * b ^ 3) / √A ≤ 1 / √(A * (1 + b)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hb
  have hs : 0 < √(A * (1 + b)) := Real.sqrt_pos.2 (mul_pos hA (by linarith))
  have hA' : 0 < √A := Real.sqrt_pos.2 hA
  rw [div_le_div_iff₀ hA' hs, one_mul]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (mul_pos hA (by linarith)).le]
  have h3 : (1 - b / 2 + 3 / 8 * b ^ 2 - 5 / 16 * b ^ 3) ^ 2 * (1 + b) =
      1 - b ^ 4 * (35 / 64 - 14 / 64 * b + 35 / 256 * b ^ 2 - 25 / 256 * b ^ 3) := by ring
  have h4 : 0 ≤ 35 / 64 - 14 / 64 * b + 35 / 256 * b ^ 2 - 25 / 256 * b ^ 3 := by
    have : b ^ 3 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
    nlinarith [sq_nonneg b]
  calc _ = A * ((1 - b / 2 + 3 / 8 * b ^ 2 - 5 / 16 * b ^ 3) ^ 2 * (1 + b)) := by ring
    _ ≤ A * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hA.le
      rw [h3]
      linarith [mul_nonneg (by positivity : 0 ≤ b ^ 4) h4]
    _ = A := mul_one A

/-- **Six points.** The value `1/|y|` minus the average over `y ± r eᵢ` is at most
`25 r⁴ / (|y| (|y|² + r²)²)`. The sum on the left is six times this difference. -/
theorem sum_six_points_le {y : R3} (hy : y ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∑ i, ((1 / ‖y‖ - 1 / ‖y - EuclideanSpace.single i r‖) +
      (1 / ‖y‖ - 1 / ‖y - EuclideanSpace.single i (-r)‖)) ≤
      150 * (r ^ 2 * (r ^ 2 / (‖y‖ * (‖y‖ ^ 2 + r ^ 2) ^ 2))) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set s := ‖y‖ with hs
  rcases le_or_gt s (2 * r) with h | h
  · -- near the origin
    have h1 : ∀ i, (1 / s - 1 / ‖y - EuclideanSpace.single i r‖) +
        (1 / s - 1 / ‖y - EuclideanSpace.single i (-r)‖) ≤ 2 / s := fun i => by
      have h2 : 0 ≤ 1 / ‖y - EuclideanSpace.single i r‖ := by positivity
      have h3 : 0 ≤ 1 / ‖y - EuclideanSpace.single i (-r)‖ := by positivity
      have h4 : 2 / s = 1 / s + 1 / s := by ring
      linarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h5 : (s ^ 2 + r ^ 2) ^ 2 ≤ 25 * r ^ 4 := by
      have : s ^ 2 ≤ 4 * r ^ 2 := by nlinarith
      nlinarith [sq_nonneg s, sq_nonneg r]
    have h6 : 150 * (r ^ 2 * (r ^ 2 / (s * (s ^ 2 + r ^ 2) ^ 2))) =
        6 / s * (25 * r ^ 4 / (s ^ 2 + r ^ 2) ^ 2) := by
      field_simp
      ring
    rw [h6]
    have h7 : 1 ≤ 25 * r ^ 4 / (s ^ 2 + r ^ 2) ^ 2 := (one_le_div (by positivity)).2 h5
    calc 3 • (2 / s) = 6 / s * 1 := by rw [nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  · -- far from the origin
    set A := s ^ 2 + r ^ 2 with hA
    have hA0 : 0 < A := by positivity
    have hA' : 0 < √A := Real.sqrt_pos.2 hA0
    let b : Fin 3 → ℝ := fun i => 2 * r * y i / A
    have hyi : ∀ i, |y i| ≤ s := fun i => PiLp.norm_apply_le y i
    have hb : ∀ i, |b i| < 1 := fun i => by
      simp only [b]
      rw [abs_div, abs_of_pos hA0, div_lt_one hA0, abs_mul, abs_of_pos (by positivity)]
      nlinarith [hyi i, sq_nonneg (s - 2 * r)]
    have hn : ∀ i (c : ℝ), ‖y - EuclideanSpace.single i c‖ ^ 2 = s ^ 2 - 2 * c * y i + c ^ 2 := by
      intro i c
      rw [norm_sub_sq_real, EuclideanSpace.inner_single_right, PiLp.norm_single, Real.norm_eq_abs,
        sq_abs]
      simp only [conj_trivial]
      ring
    have hp : ∀ i, 1 / ‖y - EuclideanSpace.single i r‖ + 1 / ‖y - EuclideanSpace.single i (-r)‖ ≥
        (2 + 3 / 4 * b i ^ 2) / √A := fun i => by
      have h1 := taylor_le hA0 (b := -b i) (by rw [abs_neg]; exact hb i)
      have h2 := taylor_le hA0 (hb i)
      have h3 : A * b i = 2 * r * y i := by simp only [b]; field_simp
      have h4 : A * (1 + -b i) = ‖y - EuclideanSpace.single i r‖ ^ 2 := by
        rw [hn]; linear_combination -h3
      have h5 : A * (1 + b i) = ‖y - EuclideanSpace.single i (-r)‖ ^ 2 := by
        rw [hn]; linear_combination h3
      rw [h4, Real.sqrt_sq (norm_nonneg _)] at h1
      rw [h5, Real.sqrt_sq (norm_nonneg _)] at h2
      refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
      ring
    have hbs : ∑ i, b i ^ 2 = 4 * r ^ 2 * s ^ 2 / A ^ 2 := by
      rw [hs, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    have h1 : ∑ i, ((1 / s - 1 / ‖y - EuclideanSpace.single i r‖) +
        (1 / s - 1 / ‖y - EuclideanSpace.single i (-r)‖)) ≤
        6 / s - (6 + 3 * (r ^ 2 * s ^ 2 / A ^ 2)) / √A := by
      have h2 : ∑ i, ((1 / s - 1 / ‖y - EuclideanSpace.single i r‖) +
          (1 / s - 1 / ‖y - EuclideanSpace.single i (-r)‖)) ≤
          ∑ i, (2 / s - (2 + 3 / 4 * b i ^ 2) / √A) :=
        Finset.sum_le_sum fun i _ => by
          have := hp i
          have h4 : 2 / s = 1 / s + 1 / s := by ring
          linarith
      refine h2.trans (le_of_eq ?_)
      have h3 : ∑ i, (2 + 3 / 4 * b i ^ 2) = 6 + 3 * (r ^ 2 * s ^ 2 / A ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbs, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [Finset.sum_sub_distrib, ← Finset.sum_div (f := fun i => 2 + 3 / 4 * b i ^ 2), h3,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    refine h1.trans ?_
    -- one variable `q = r² / A` is left
    set q := r ^ 2 / A with hq
    have hq0 : 0 < q := by positivity
    have hq1 : q < 1 := (div_lt_one hA0).2 (by rw [hA]; nlinarith [sq_nonneg s, pow_pos hy0 2])
    have hs2 : s ^ 2 = A * (1 - q) := by rw [hq]; field_simp; rw [hA]; ring
    have h2 : r ^ 2 * s ^ 2 / A ^ 2 = q * (1 - q) := by rw [hs2, hq]; field_simp
    have h3 : √A * (1 - q / 2 - q ^ 2 / 2) ≤ s := by
      refine abs_le_of_sq_le_sq' ?_ hy0.le |>.2
      rw [mul_pow, Real.sq_sqrt hA0.le, hs2]
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      nlinarith [mul_pos hq0 hq0, mul_nonneg (sq_nonneg q) (sub_nonneg.2 hq1.le)]
    have h4 : 150 * (r ^ 2 * (r ^ 2 / (s * A ^ 2))) = 150 * q ^ 2 / s := by
      rw [hq]; field_simp
    rw [h2, h4, sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_div]
    rw [div_le_div_iff₀ hy0 hA']
    have h5 : 0 ≤ 6 + 3 * (q * (1 - q)) := by nlinarith [mul_pos hq0 (sub_pos.2 hq1)]
    calc (6 - 150 * q ^ 2) * √A ≤
          √A * (1 - q / 2 - q ^ 2 / 2) * (6 + 3 * (q * (1 - q))) := by
          have : 0 ≤ √A * (q ^ 2 * (150 - 7.5 + 1.5 * q ^ 2)) := by positivity
          nlinarith
      _ ≤ s * (6 + 3 * (q * (1 - q))) := mul_le_mul_of_nonneg_right h3 h5
      _ = _ := mul_comm _ _

end MolecularGround
