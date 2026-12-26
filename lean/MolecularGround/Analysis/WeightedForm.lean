module

public import MolecularGround.Analysis.Jets

/-!
# The matrix of a weighted form of second order

Conjugate the form `∫ ½ ∑ k_p ∂_p u (∂_p φ - j_p φ) + (U - E) u φ` with a weight `e^F`. With
`f = ∇F` and `U = w q` it is the form of the matrix `formMatrix` on the fields `(q u, u, ∇u)`. If
the numbers `k_p` lie in one half-plane, the form is bounded below by the gradient, up to terms that
contain `u` (`le_re_formMatrix`).
-/

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix with the coefficients `k`, the drift `j`, the gradient `f` of the weight, the
potential `w` in units of `q` and the energy `E`. -/
def formMatrix (k j : ι → ℂ) (f : ι → ℝ) (w E : ℂ) : Option (Option ι) → Option (Option ι) → ℂ
  | none, _ => 0
  | some none, none => w
  | some none, some none => -(1 / 2 * ∑ p, k p * f p * (f p - j p)) - E
  | some none, some (some p) => 1 / 2 * (k p * (f p - j p))
  | some (some _), none => 0
  | some (some p), some none => -(1 / 2 * (k p * f p))
  | some (some p), some (some p') => if p = p' then 1 / 2 * k p else 0

/-- The form of the matrix. -/
lemma sum_formMatrix (k j : ι → ℂ) (f : ι → ℝ) (w E : ℂ)
    (φ v : EuclideanSpace ℂ (Option (Option ι))) :
    ∑ i, star (φ i) * ∑ i', formMatrix k j f w E i i' * v i' =
      (∑ p, 1 / 2 * k p * ((star (φ (some (some p))) + (f p - j p) * star (φ (some none))) *
        (v (some (some p)) - f p * v (some none)))) +
      star (φ (some none)) * (w * v none - E * v (some none)) := by
  have h1 : ∀ p, ∑ p', formMatrix k j f w E (some (some p)) (some (some p')) * v (some (some p')) =
      1 / 2 * k p * v (some (some p)) := fun p => by simp [formMatrix]
  simp only [Fintype.sum_option, h1]
  simp only [formMatrix, zero_mul, Finset.sum_const_zero, add_zero, mul_zero, zero_add]
  have h2 : ∀ p, 1 / 2 * k p * ((star (φ (some (some p))) + (f p - j p) * star (φ (some none))) *
      (v (some (some p)) - f p * v (some none))) =
      star (φ (some none)) * (1 / 2 * (k p * (f p - j p)) * v (some (some p))) -
        star (φ (some none)) * (1 / 2) * v (some none) * (k p * f p * (f p - j p)) +
        star (φ (some (some p))) * (-(1 / 2 * (k p * f p)) * v (some none) +
          1 / 2 * k p * v (some (some p))) := fun p => by ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma norm_formMatrix_le {k j : ι → ℂ} {f : ι → ℝ} {w E : ℂ} {M : ℝ} (hM : 1 ≤ M)
    (hk : ∀ p, ‖k p‖ ≤ M) (hj : ∀ p, ‖j p‖ ≤ M) (hf : ∀ p, |f p| ≤ M) (hw : ‖w‖ ≤ M)
    (hE : ‖E‖ ≤ M) : ‖formMatrix k j f w E‖ ≤ (1 + Fintype.card ι) * M ^ 3 := by
  have hM0 : 0 ≤ M := by linarith
  have h1 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have h2 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have hd : (0 : ℝ) ≤ Fintype.card ι * M ^ 3 := by positivity
  have h3 : ∀ p, ‖(f p : ℂ) - j p‖ ≤ 2 * M := fun p => (norm_sub_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hf p, hj p])
  have h4 : ∀ p, ‖(f p : ℂ)‖ ≤ M := fun p => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf p
  have h5 : ∀ p, ‖k p * (f p - j p)‖ ≤ 2 * M ^ 2 := fun p => by
    rw [norm_mul]
    exact (mul_le_mul (hk p) (h3 p) (norm_nonneg _) hM0).trans_eq (by ring)
  have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hB : (0 : ℝ) ≤ (1 + Fintype.card ι) * M ^ 3 := by positivity
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i => (pi_norm_le_iff_of_nonneg hB).2 fun i' => ?_
  rcases i with _ | _ | p
  · simpa [formMatrix] using hB
  · rcases i' with _ | _ | p'
    · exact hw.trans (by linarith)
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, h6]
      have h7 : ‖∑ p, k p * f p * (f p - j p)‖ ≤ Fintype.card ι * (2 * M ^ 3) := by
        refine (norm_sum_le_of_le _ fun p _ => (?_ : _ ≤ 2 * M ^ 3)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        rw [mul_right_comm, norm_mul]
        exact (mul_le_mul (h5 p) (h4 p) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      linarith
    · change ‖(1 / 2 : ℂ) * (k p' * (f p' - j p'))‖ ≤ _
      rw [norm_mul, h6]
      linarith [h5 p']
  · rcases i' with _ | _ | p'
    · simpa [formMatrix] using hB
    · change ‖-((1 / 2 : ℂ) * (k p * f p))‖ ≤ _
      rw [norm_neg, norm_mul, h6, norm_mul]
      have := mul_le_mul (hk p) (h4 p) (norm_nonneg _) hM0
      nlinarith
    · change ‖if p = p' then (1 / 2 : ℂ) * k p else 0‖ ≤ _
      split_ifs
      · rw [norm_mul, h6]
        linarith [hk p]
      · simpa using hB

/-- **The form is bounded below by the gradient.** All other terms contain `u`. -/
lemma le_re_formMatrix {k j : ι → ℂ} {f : ι → ℝ} {w E ω : ℂ} {M c a : ℝ} (hM : 1 ≤ M) (hc : 0 < c)
    (ha : 0 < a) (hω : ‖ω‖ ≤ M) (hk : ∀ p, ‖k p‖ ≤ M) (hj : ∀ p, ‖j p‖ ≤ M) (hf : ∀ p, |f p| ≤ M)
    (hw : ‖w‖ ≤ M) (hE : ‖E‖ ≤ M) (hkc : ∀ p, c ≤ (ω * k p).re)
    (v : EuclideanSpace ℂ (Option (Option ι))) :
    c / 4 * ∑ p, ‖v (some (some p))‖ ^ 2 - (a * ‖v none‖ ^ 2 +
      ((1 / a + 1 + Fintype.card ι) * M ^ 4 + 4 * Fintype.card ι / c * M ^ 6) *
        ‖v (some none)‖ ^ 2) ≤
      (ω * ∑ i, star (v i) * ∑ i', formMatrix k j f w E i i' * v i').re := by
  have hM0 : 0 ≤ M := by linarith
  set u := v (some none) with hu
  have hstar : ∀ z : ℂ, ‖star z‖ = ‖z‖ := fun z => norm_star z
  have h1 : ∀ p, c / 4 * ‖v (some (some p))‖ ^ 2 - (M ^ 4 + 4 / c * M ^ 6) * ‖u‖ ^ 2 ≤
      (ω * (1 / 2 * k p * ((star (v (some (some p))) + (f p - j p) * star u) *
        (v (some (some p)) - f p * u)))).re := by
    intro p
    set g := v (some (some p)) with hg
    have h2 : ω * (1 / 2 * k p * ((star g + (f p - j p) * star u) * (g - f p * u))) =
        ((1 / 2 * ‖g‖ ^ 2 : ℝ) : ℂ) * (ω * k p) + 1 / 2 * (ω * k p) *
          (-(f p * (star g * u)) + (f p - j p) * (star u * g) -
            (f p - j p) * f p * (star u * u)) := by
      have h3 : star g * g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at h3 ⊢
      linear_combination (1 / 2 * ω * k p) * h3
    have h3 : ‖(f p : ℂ) - j p‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hf p, hj p])
    have h4 : ‖(f p : ℂ)‖ ≤ M := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hf p
    have h5 : ‖1 / 2 * (ω * k p) * (-(f p * (star g * u)) + (f p - j p) * (star u * g) -
        (f p - j p) * f p * (star u * u))‖ ≤ 3 / 2 * M ^ 3 * (‖g‖ * ‖u‖) + M ^ 4 * ‖u‖ ^ 2 := by
      have h6 : ‖(1 / 2 * (ω * k p) : ℂ)‖ ≤ 1 / 2 * M ^ 2 := by
        rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hω (hk p) (norm_nonneg _) hM0) (by norm_num)
      have h7 : ‖(f p : ℂ) * (star g * u)‖ ≤ M * (‖g‖ * ‖u‖) := by
        rw [norm_mul, norm_mul, hstar]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      have h8 : ‖((f p : ℂ) - j p) * (star u * g)‖ ≤ 2 * M * (‖g‖ * ‖u‖) := by
        rw [norm_mul, norm_mul, hstar, mul_comm ‖u‖]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
      have h9 : ‖((f p : ℂ) - j p) * f p * (star u * u)‖ ≤ 2 * M * M * ‖u‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, hstar, ← sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 (norm_nonneg _) (by positivity))
          (by positivity)
      rw [norm_mul]
      calc _ ≤ 1 / 2 * M ^ 2 * (M * (‖g‖ * ‖u‖) + 2 * M * (‖g‖ * ‖u‖) + 2 * M * M * ‖u‖ ^ 2) := by
            refine mul_le_mul h6 ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add ?_ h8)) h9)) (norm_nonneg _) (by positivity)
            rwa [norm_neg]
        _ = _ := by ring
    have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h5)).1
    have h7 : 3 / 2 * M ^ 3 * (‖g‖ * ‖u‖) ≤ c / 4 * ‖g‖ ^ 2 + 4 / c * M ^ 6 * ‖u‖ ^ 2 := by
      have h8 : 4 / c * M ^ 6 * ‖u‖ ^ 2 = c / 4 * (4 / c * M ^ 3 * ‖u‖) ^ 2 := by
        field_simp
      have h9 : c / 4 * (4 / c * M ^ 3 * ‖u‖) = M ^ 3 * ‖u‖ := by field_simp
      rw [h8]
      have h10 : 0 ≤ ‖g‖ * (M ^ 3 * ‖u‖) := by positivity
      have h11 := mul_nonneg (by positivity : 0 ≤ c / 4) (sq_nonneg (‖g‖ - 4 / c * M ^ 3 * ‖u‖))
      have h12 : c / 4 * (‖g‖ - 4 / c * M ^ 3 * ‖u‖) ^ 2 = c / 4 * ‖g‖ ^ 2 +
          c / 4 * (4 / c * M ^ 3 * ‖u‖) ^ 2 - 2 * (‖g‖ * (c / 4 * (4 / c * M ^ 3 * ‖u‖))) := by ring
      rw [h9] at h12
      linarith
    rw [h2, Complex.add_re, Complex.re_ofReal_mul]
    have h8 := mul_le_mul_of_nonneg_left (hkc p) (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖g‖ ^ 2)
    nlinarith
  have h2 : -(a * ‖v none‖ ^ 2 + (1 / a + 1) * M ^ 4 * ‖u‖ ^ 2) ≤
      (ω * (star u * (w * v none - E * u))).re := by
    have h3 : ‖ω * (star u * (w * v none - E * u))‖ ≤
        M ^ 2 * (‖v none‖ * ‖u‖) + M ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_mul, norm_mul, hstar]
      calc _ ≤ M * (‖u‖ * (M * ‖v none‖ + M * ‖u‖)) := by
            refine mul_le_mul hω (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_)
              (norm_nonneg _)) (by positivity) hM0
            rw [norm_mul, norm_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
        _ = _ := by ring
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
    have h5 : M ^ 2 * (‖v none‖ * ‖u‖) ≤ a * ‖v none‖ ^ 2 + 1 / a * M ^ 4 * ‖u‖ ^ 2 := by
      have h6 : 1 / a * M ^ 4 * ‖u‖ ^ 2 = a * (1 / a * M ^ 2 * ‖u‖) ^ 2 := by field_simp
      have h7 : a * (1 / a * M ^ 2 * ‖u‖) = M ^ 2 * ‖u‖ := by field_simp
      rw [h6]
      have h8 : 0 ≤ ‖v none‖ * (M ^ 2 * ‖u‖) := by positivity
      have h9 := mul_nonneg ha.le (sq_nonneg (‖v none‖ - 1 / a * M ^ 2 * ‖u‖))
      have h10 : a * (‖v none‖ - 1 / a * M ^ 2 * ‖u‖) ^ 2 = a * ‖v none‖ ^ 2 +
          a * (1 / a * M ^ 2 * ‖u‖) ^ 2 - 2 * (‖v none‖ * (a * (1 / a * M ^ 2 * ‖u‖))) := by ring
      rw [h7] at h10
      linarith
    have h6 : M ^ 2 * ‖u‖ ^ 2 ≤ M ^ 4 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) (sq_nonneg _)
    linarith
  have h4 : ∀ F : ι → ℂ, (ω * ∑ p, F p).re = ∑ p, (ω * F p).re := fun F => by
    rw [Finset.mul_sum, Complex.re_sum]
  rw [sum_formMatrix, mul_add, Complex.add_re, h4]
  have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => h1 p
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h3
  refine le_trans (le_of_eq ?_) (add_le_add h3 h2)
  ring

end MolecularGround
