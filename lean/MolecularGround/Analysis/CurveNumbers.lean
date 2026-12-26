module

public import MolecularGround.Analysis.CurveFamily

/-!
# The numbers of the equation on the curve

At one point the speed of the curve in one coordinate is `1 - i a` with `0 ≤ a ≤ A`. The inverse of
its square has a positive real part after multiplication by `1 - i A` (`le_re_rotated`). So the
kinetic part of the equation bounds the square of the derivative (`le_re_kinetic`). The transport
along the curve is at most the imaginary part of the kinetic part plus a term that can be integrated
by parts (`re_transport_le`).
-/

@[expose] public noncomputable section

namespace MolecularGround

variable {a A : ℝ}

lemma one_sub_mul_I_ne_zero (a : ℝ) : 1 - (a : ℂ) * Complex.I ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

lemma inv_one_sub_mul_I (a : ℝ) : (1 - (a : ℂ) * Complex.I)⁻¹ =
    ⟨1 / (1 + a ^ 2), a / (1 + a ^ 2)⟩ := by
  have h : 1 + a ^ 2 ≠ 0 := by positivity
  refine inv_eq_of_mul_eq_one_right ?_
  apply Complex.ext <;> simp <;> field_simp
  ring

lemma norm_inv_one_sub_mul_I_le (a : ℝ) : ‖(1 - (a : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  refine inv_le_one_of_one_le₀ ?_
  have h := Complex.abs_re_le_norm (1 - (a : ℂ) * Complex.I)
  simpa using h

/-- **The kinetic part is positive after a rotation.** -/
lemma le_re_rotated (ha : 0 ≤ a) (hA : a ≤ A) :
    1 / (1 + A ^ 2) ≤ ((1 - A * Complex.I) * (1 - (a : ℂ) * Complex.I)⁻¹ ^ 2).re := by
  have h1 : 1 / (1 + A ^ 2) ≤ 1 / (1 + a ^ 2) := by gcongr
  refine h1.trans ?_
  have h2 : ((1 - A * Complex.I) * (1 - (a : ℂ) * Complex.I)⁻¹ ^ 2).re =
      (1 - a ^ 2 + 2 * A * a) / (1 + a ^ 2) ^ 2 := by
    rw [inv_one_sub_mul_I, sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp
    ring
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha (sub_nonneg.2 hA), sq_nonneg a, mul_nonneg (mul_nonneg ha
    (sub_nonneg.2 hA)) (sq_nonneg a)]

/-- The kinetic part in one coordinate. Here `v` is the value of the function and `w` is its
derivative. -/
lemma le_re_kinetic (ha : 0 ≤ a) (hA : a ≤ A) {b : ℝ} {z : ℂ} (hz : ‖z‖ ≤ b) (v w : ℂ) :
    3 / (8 * (1 + A) ^ 2) * ‖w‖ ^ 2 ≤
      ((1 - A * Complex.I) * ((1 - (a : ℂ) * Complex.I)⁻¹ ^ 2 / 2 *
        ((star w + z * star v) * w))).re + (1 + A) ^ 4 * b ^ 2 / 2 * ‖v‖ ^ 2 := by
  have hA0 := ha.trans hA
  set s : ℝ := 1 + A with hs
  have hs1 : 1 ≤ s := by linarith
  set J : ℂ := (1 - A * Complex.I) * (1 - (a : ℂ) * Complex.I)⁻¹ ^ 2 with hJ
  have h1 : (1 - A * Complex.I) * ((1 - (a : ℂ) * Complex.I)⁻¹ ^ 2 / 2 *
      ((star w + z * star v) * w)) = ((‖w‖ ^ 2 / 2 : ℝ) : ℂ) * J + J / 2 * (z * star v * w) := by
    push_cast
    rw [← Complex.conj_mul', hJ, Complex.star_def]
    ring
  have h2 : 1 / s ^ 2 ≤ J.re := by
    refine le_trans ?_ (le_re_rotated ha hA)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h3 : ‖J‖ ≤ s := by
    rw [hJ, norm_mul, norm_pow]
    have h4 : ‖1 - A * Complex.I‖ ≤ s := by
      refine (norm_sub_le _ _).trans_eq ?_
      simp [abs_of_nonneg hA0, hs]
    exact (mul_le_mul h4 (pow_le_one₀ (norm_nonneg _) (norm_inv_one_sub_mul_I_le a))
      (by positivity) (by linarith)).trans_eq (mul_one s)
  have h4 : -(s / 2 * (b * ‖v‖ * ‖w‖)) ≤ (J / 2 * (z * star v * w)).re := by
    refine le_trans (neg_le_neg ?_) (neg_le_of_abs_le (Complex.abs_re_le_norm _))
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_star]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    gcongr
  rw [h1, Complex.add_re, Complex.re_ofReal_mul]
  have h5 : ‖w‖ ^ 2 / 2 * (1 / s ^ 2) ≤ ‖w‖ ^ 2 / 2 * J.re :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : 0 ≤ (‖w‖ / s - 2 * s ^ 2 * b * ‖v‖) ^ 2 / 8 := by positivity
  have h7 : (‖w‖ / s - 2 * s ^ 2 * b * ‖v‖) ^ 2 / 8 = ‖w‖ ^ 2 / 2 * (1 / s ^ 2) -
      3 / (8 * s ^ 2) * ‖w‖ ^ 2 - s / 2 * (b * ‖v‖ * ‖w‖) + s ^ 4 * b ^ 2 / 2 * ‖v‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- **The transport in one coordinate.** Here `v` is the value of the function, `w` is its
derivative, `s` is the slope of the curve, and `m f = s`. -/
lemma re_transport_le (ha : 0 ≤ a) {m f s : ℝ} (hm : 0 ≤ m) (hf : m * f = s) (v w : ℂ) :
    (star v * (-(s * Complex.I) * (1 - (a : ℂ) * Complex.I)⁻¹ * w)).re ≤
      ((1 - (a : ℂ) * Complex.I)⁻¹ ^ 2 / 2 * ((m * star w + 2 * s * star v) * w)).im +
        s * a / (1 + a ^ 2) * ((star v * w).re + f * ‖v‖ ^ 2) := by
  have h0 : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have h1 : ((1 - (a : ℂ) * Complex.I)⁻¹ ^ 2 / 2 * ((m * star w + 2 * s * star v) * w)).im +
      s * a / (1 + a ^ 2) * ((star v * w).re + f * ‖v‖ ^ 2) -
      (star v * (-(s * Complex.I) * (1 - (a : ℂ) * Complex.I)⁻¹ * w)).re =
      m * a / (1 + a ^ 2) ^ 2 * ((w.re + f * v.re + a * f * v.im) ^ 2 +
        (w.im + f * v.im - a * f * v.re) ^ 2) := by
    rw [inv_one_sub_mul_I, ← hf, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq (_ : ℂ),
      show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    field_simp
    ring
  have h2 : 0 ≤ m * a / (1 + a ^ 2) ^ 2 * ((w.re + f * v.re + a * f * v.im) ^ 2 +
        (w.im + f * v.im - a * f * v.re) ^ 2) := by positivity
  linarith

end MolecularGround
