module

public import Mathlib

/-!
# The energy form in turned coordinates at one point

All coordinates but those of one electron are multiplied by a complex number `e` of modulus one and
real part `ϑ > 0`. With the exponent `D R - γ e f`, where `R` is the complex radius and `f` is
real, the integrand of the energy form is bounded below by a gain from the decreasing weight, minus
terms that contain the gradient of the cutoff (`re_turnedForm_ge`).
-/

open scoped ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} {e P : ℂ} {ϑ δ D γ : ℝ}

/-- The two coefficients of the kinetic energy. -/
def IsTurnCoeff (e a : ℂ) : Prop := a = 1 ∨ a = conj e ^ 2

section Coefficients

variable (he : ‖e‖ = 1) (hϑ : e.re = ϑ) (h0 : 0 < ϑ) (hP : ‖P - e‖ ≤ δ) (hδ : δ ≤ ϑ / 2)

include he in
lemma mul_conj_eq_one : e * conj e = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
  simp

include he in
lemma IsTurnCoeff.norm {a : ℂ} (ha : IsTurnCoeff e a) : ‖a‖ = 1 := by
  rcases ha with rfl | rfl
  · simp
  · rw [norm_pow, Complex.norm_conj, he, one_pow]

include he hϑ in
lemma re_le_one_of_unit : ϑ ≤ 1 := by
  rw [← hϑ, ← he]
  exact Complex.re_le_norm e

include he hϑ hP hδ in
lemma norm_near_unit_le : ‖P‖ ≤ 3 / 2 := by
  have h1 := norm_add_le e (P - e)
  rw [add_sub_cancel, he] at h1
  linarith [re_le_one_of_unit he hϑ]

include he hϑ hP hδ in
lemma half_le_norm_near_unit : 1 / 2 ≤ ‖P‖ := by
  have h1 := norm_sub_norm_le e (e - P)
  rw [sub_sub_cancel, he, norm_sub_rev] at h1
  linarith [re_le_one_of_unit he hϑ]

/-- The part of a product with a number near `e`. -/
lemma abs_re_im_mul_sub_le (z : ℂ) (hz : ‖z‖ = 1) (hP : ‖P - e‖ ≤ δ) :
    |(z * P).re - (z * e).re| ≤ δ ∧ |(z * P).im - (z * e).im| ≤ δ := by
  have h1 : ‖z * P - z * e‖ ≤ δ := by rwa [← mul_sub, norm_mul, hz, one_mul]
  exact ⟨by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h1,
    by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans h1⟩

include he in
lemma im_sq_eq : e.im ^ 2 = 1 - e.re ^ 2 := by
  have h1 := Complex.sq_norm e
  rw [he, Complex.normSq_apply] at h1
  linarith

include he hϑ hP hδ in
lemma half_le_re_coeff {a : ℂ} (ha : IsTurnCoeff e a) : ϑ / 2 ≤ (a * P).re := by
  have h1 := (abs_le.1 (abs_re_im_mul_sub_le (e := e) a (ha.norm he) hP).1).1
  have h2 : (a * e).re = ϑ := by
    rcases ha with rfl | rfl
    · rw [one_mul, hϑ]
    · rw [sq, mul_assoc, mul_comm (conj e) e, mul_conj_eq_one he, mul_one, Complex.conj_re, hϑ]
  linarith

include he hϑ h0 hP hδ in
lemma abs_im_coeff_le {a : ℂ} (ha : IsTurnCoeff e a) : |(e * (a * P)).im| ≤ 5 / 2 * ϑ := by
  have hz : ‖e * a‖ = 1 := by rw [norm_mul, he, ha.norm he, one_mul]
  have h1 := (abs_re_im_mul_sub_le (e := e) (e * a) hz hP).2
  rw [mul_assoc] at h1
  have h2 : |(e * a * e).im| ≤ 2 * ϑ := by
    rcases ha with rfl | rfl
    · rw [mul_one, Complex.mul_im, ← hϑ, abs_le]
      have h3 := abs_le.1 (Complex.abs_im_le_norm e)
      rw [he] at h3
      constructor <;> nlinarith [h3.1, h3.2, hϑ]
    · have h3 : e * conj e ^ 2 * e = 1 := by
        calc _ = (e * conj e) * (e * conj e) := by ring
          _ = 1 := by rw [mul_conj_eq_one he, one_mul]
      rw [h3, Complex.one_im, abs_zero]
      positivity
  calc |(e * (a * P)).im| ≤ |(e * (a * P)).im - (e * a * e).im| + |(e * a * e).im| := by
        have := abs_add_le ((e * (a * P)).im - (e * a * e).im) (e * a * e).im
        rwa [sub_add_cancel] at this
    _ ≤ δ + 2 * ϑ := add_le_add h1 h2
    _ ≤ _ := by linarith

include he hϑ h0 hP hδ in
lemma re_coeff_le {a : ℂ} (ha : IsTurnCoeff e a) : (e ^ 2 * (a * P)).re ≤ 4 * ϑ := by
  have hz : ‖e ^ 2 * a‖ = 1 := by rw [norm_mul, norm_pow, he, ha.norm he, one_pow, one_mul]
  have h1 := (abs_le.1 (abs_re_im_mul_sub_le (e := e) (e ^ 2 * a) hz hP).1).2
  rw [mul_assoc] at h1
  have h2 : (e ^ 2 * a * e).re ≤ ϑ := by
    have h4 := im_sq_eq he
    have h5 := re_le_one_of_unit he hϑ
    rcases ha with rfl | rfl
    · have h3 : (e ^ 2 * 1 * e).re = e.re ^ 3 - 3 * e.re * e.im ^ 2 := by
        rw [mul_one, ← pow_succ]
        simp [pow_succ]
        ring
      rw [h3, h4, hϑ]
      nlinarith [pow_pos h0 2, pow_pos h0 3]
    · have h3 : e ^ 2 * conj e ^ 2 * e = e := by
        calc _ = (e * conj e) * (e * conj e) * e := by ring
          _ = e := by rw [mul_conj_eq_one he, one_mul, one_mul]
      rw [h3, hϑ]
  linarith

end Coefficients

/-- The product rule for one coordinate, with the terms sorted by their size. Here `V` and `v` are
the function and its derivative after multiplication by the exponential, `R` and `F` are the
derivatives of the radius and of `f`, and `(2 χ c - χ² B) P + χ² Q` is that of the cutoff factor. -/
lemma turned_term_eq {a R Q V v : ℂ} {A F B c χ : ℝ} (hP0 : P ≠ 0) (hR : a * P * R = A) :
    a * ((((2 * χ * c - χ ^ 2 * B : ℝ) : ℂ) * P + (χ : ℂ) ^ 2 * Q) * conj V +
      (χ : ℂ) ^ 2 * P * ((D * R - γ * e * F) * conj V + conj v)) *
        (v - (D * R - γ * e * F) * V) =
      (χ : ℂ) ^ 2 * (a * P) * (v * conj v) +
      (χ : ℂ) ^ 2 * (D * A - γ * F * (e * (a * P))) * (conj V * v - V * conj v) +
      a * (((2 * χ * c - χ ^ 2 * B : ℝ) : ℂ) * P + (χ : ℂ) ^ 2 * Q) * (conj V * v) -
      ((2 * χ * c - χ ^ 2 * B : ℝ) : ℂ) * (D * A - γ * F * (e * (a * P))) * (V * conj V) +
      (χ : ℂ) ^ 2 * (Q * P⁻¹) * (γ * F * (e * (a * P))) * (V * conj V) -
      (χ : ℂ) ^ 2 * γ ^ 2 * F ^ 2 * (e ^ 2 * (a * P)) * (V * conj V) -
      (χ : ℂ) ^ 2 * D * (Q * A * P⁻¹) * (V * conj V) -
      (χ : ℂ) ^ 2 * (D ^ 2 * (A * R) - 2 * D * γ * e * (A * F)) * (V * conj V) := by
  have h1 : a * R = A * P⁻¹ := by
    field_simp
    linear_combination hR
  set M : ℂ := ((2 * χ * c - χ ^ 2 * B : ℝ) : ℂ)
  set W := P⁻¹ with hW
  have hWP : P * W = 1 := mul_inv_cancel₀ hP0
  -- The coefficient times the derivative of the exponent.
  have hK : a * P * (D * R - γ * e * F) = D * A - γ * F * (e * (a * P)) := by
    linear_combination D * hR
  have hG : a * (D * R - γ * e * F) = (D * A - γ * F * (e * (a * P))) * W := by
    linear_combination D * h1 + γ * e * F * a * hWP
  linear_combination (-M * (V * conj V) + (χ : ℂ) ^ 2 * (conj V * v) -
    (χ : ℂ) ^ 2 * (D * R - γ * e * F) * (V * conj V) - (χ : ℂ) ^ 2 * (V * conj v)) * hK -
    (χ : ℂ) ^ 2 * Q * (V * conj V) * hG + (χ : ℂ) ^ 2 * D * γ * F * e * (V * conj V) * hR

section Estimate

variable (he : ‖e‖ = 1) (hϑ : e.re = ϑ) (h0 : 0 < ϑ) (hP : ‖P - e‖ ≤ δ) (hδ : δ ≤ ϑ / 2)
  (hγ : 0 ≤ γ)

include he hϑ h0 hP hδ hγ in
/-- The lower bound for one coordinate. -/
lemma re_turned_term_ge {a Q V v : ℂ} {A F B c χ : ℝ} (ha : IsTurnCoeff e a) :
    χ ^ 2 * ‖V‖ ^ 2 * (D * (A * B) - 60 * γ ^ 2 * ϑ * F ^ 2 - 6 * B ^ 2 / ϑ - 5 * ‖Q‖ ^ 2 / ϑ) -
      ‖V‖ ^ 2 * (21 * c ^ 2 / ϑ + 2 * D * χ * (A * c)) ≤
    ((χ : ℂ) ^ 2 * (a * P) * (v * conj v) +
      (χ : ℂ) ^ 2 * (D * A - γ * F * (e * (a * P))) * (conj V * v - V * conj v) +
      a * (((2 * χ * c - χ ^ 2 * B : ℝ) : ℂ) * P + (χ : ℂ) ^ 2 * Q) * (conj V * v) -
      ((2 * χ * c - χ ^ 2 * B : ℝ) : ℂ) * (D * A - γ * F * (e * (a * P))) * (V * conj V) +
      (χ : ℂ) ^ 2 * (Q * P⁻¹) * (γ * F * (e * (a * P))) * (V * conj V) -
      (χ : ℂ) ^ 2 * γ ^ 2 * F ^ 2 * (e ^ 2 * (a * P)) * (V * conj V)).re := by
  have hPn := norm_near_unit_le he hϑ hP hδ
  have hPl := half_le_norm_near_unit he hϑ hP hδ
  have hP0 : P ≠ 0 := norm_pos_iff.1 (by linarith)
  have q1 := half_le_re_coeff he hϑ hP hδ ha
  have q2 := abs_im_coeff_le he hϑ h0 hP hδ ha
  have q3 := re_coeff_le he hϑ h0 hP hδ ha
  have hva : ‖e * (a * P)‖ ≤ 3 / 2 := by
    rw [norm_mul, norm_mul, he, ha.norm he, one_mul, one_mul]
    exact hPn
  have hx := norm_nonneg v
  have hy := norm_nonneg V
  have hQ := norm_nonneg Q
  have hvv : v * conj v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; rfl
  have hVV : V * conj V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; rfl
  have hχ : (χ : ℂ) ^ 2 = ((χ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  -- The six terms.
  have t1 : χ ^ 2 * (ϑ / 2) * ‖v‖ ^ 2 ≤ ((χ : ℂ) ^ 2 * (a * P) * (v * conj v)).re := by
    rw [hvv, hχ, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    gcongr
  have t2 : -(χ ^ 2 * (5 * γ * ϑ * |F| * (‖V‖ * ‖v‖))) ≤
      ((χ : ℂ) ^ 2 * (D * A - γ * F * (e * (a * P))) * (conj V * v - V * conj v)).re := by
    have e1 : conj V * v - V * conj v = ((2 * (conj V * v).im : ℝ) : ℂ) * Complex.I := by
      have h1 : V * conj v = conj (conj V * v) := by simp
      rw [h1, Complex.sub_conj]
    have e2 : ((χ : ℂ) ^ 2 * (D * A - γ * F * (e * (a * P))) *
        (conj V * v - V * conj v)).re =
        χ ^ 2 * (2 * γ * F * (e * (a * P)).im * (conj V * v).im) := by
      rw [e1, hχ]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [e2, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg χ)
    have e3 : |(conj V * v).im| ≤ ‖V‖ * ‖v‖ := by
      refine (Complex.abs_im_le_norm _).trans_eq ?_
      rw [norm_mul, Complex.norm_conj]
    refine (abs_le.1 ?_).1
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * γ)]
    calc _ ≤ 2 * γ * |F| * (5 / 2 * ϑ) * (‖V‖ * ‖v‖) := by gcongr
      _ = _ := by ring
  have t3 : -((3 / 2 * (2 * |χ| * |c| + χ ^ 2 * |B|) + χ ^ 2 * ‖Q‖) * (‖V‖ * ‖v‖)) ≤
      (a * (((2 * χ * c - χ ^ 2 * B : ℝ) : ℂ) * P + (χ : ℂ) ^ 2 * Q) * (conj V * v)).re := by
    refine (abs_le.1 ((Complex.abs_re_le_norm _).trans ?_)).1
    rw [norm_mul, norm_mul, ha.norm he, one_mul, norm_mul, Complex.norm_conj]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hχ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (sq_nonneg χ), mul_comm (3 / 2 : ℝ)]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg χ), abs_two]
  have t4 : (χ ^ 2 * (D * (A * B)) - 2 * D * χ * (A * c) -
      (2 * |χ| * |c| + χ ^ 2 * |B|) * (3 / 2 * γ * |F|)) * ‖V‖ ^ 2 ≤
      -(((2 * χ * c - χ ^ 2 * B : ℝ) : ℂ) * (D * A - γ * F * (e * (a * P))) *
        (V * conj V)).re := by
    rw [hVV, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    have e1 : ((D : ℂ) * A - γ * F * (e * (a * P))).re = D * A - γ * F * (e * (a * P)).re := by
      rw [Complex.sub_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.re_ofReal_mul]
    rw [e1, ← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have e2 : |(2 * χ * c - χ ^ 2 * B) * (γ * F * (e * (a * P)).re)| ≤
        (2 * |χ| * |c| + χ ^ 2 * |B|) * (3 / 2 * γ * |F|) := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg χ), abs_two]
      · rw [abs_mul, abs_mul, abs_of_nonneg hγ]
        calc γ * |F| * |(e * (a * P)).re| ≤ γ * |F| * (3 / 2) := by
              gcongr
              exact (Complex.abs_re_le_norm _).trans hva
          _ = _ := by ring
    linarith [(abs_le.1 e2).1]
  have t5 : -(χ ^ 2 * (3 * γ * |F| * ‖Q‖) * ‖V‖ ^ 2) ≤
      ((χ : ℂ) ^ 2 * (Q * P⁻¹) * (γ * F * (e * (a * P))) * (V * conj V)).re := by
    refine (abs_le.1 ((Complex.abs_re_le_norm _).trans ?_)).1
    rw [hVV, hχ, norm_mul, norm_mul, norm_mul, norm_mul Q, norm_mul ((γ : ℂ) * F), norm_mul (γ : ℂ),
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hγ, Real.norm_eq_abs, norm_inv]
    have e1 : ‖P‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    calc _ ≤ χ ^ 2 * (‖Q‖ * 2) * (γ * |F| * (3 / 2)) * ‖V‖ ^ 2 := by gcongr
      _ = _ := by ring
  have t6 : -(χ ^ 2 * (4 * γ ^ 2 * ϑ * F ^ 2) * ‖V‖ ^ 2) ≤
      -((χ : ℂ) ^ 2 * γ ^ 2 * F ^ 2 * (e ^ 2 * (a * P)) * (V * conj V)).re := by
    have e1 : (χ : ℂ) ^ 2 * γ ^ 2 * F ^ 2 = ((χ ^ 2 * γ ^ 2 * F ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hVV, e1, Complex.re_mul_ofReal, Complex.re_ofReal_mul, neg_le_neg_iff]
    calc _ ≤ χ ^ 2 * γ ^ 2 * F ^ 2 * (4 * ϑ) * ‖V‖ ^ 2 := by gcongr
      _ = _ := by ring
  simp only [Complex.add_re, Complex.sub_re]
  -- Squares that absorb the products.
  have s1 : 0 ≤ ϑ / 8 * (|χ| * ‖v‖ - 20 * γ * |χ| * |F| * ‖V‖) ^ 2 := by positivity
  have s2 : 0 ≤ ϑ / 8 * (|χ| * ‖v‖ - 12 * |c| * ‖V‖ / ϑ) ^ 2 := by positivity
  have s3 : 0 ≤ ϑ / 8 * (|χ| * ‖v‖ - 6 * |χ| * |B| * ‖V‖ / ϑ) ^ 2 := by positivity
  have s4 : 0 ≤ ϑ / 8 * (|χ| * ‖v‖ - 4 * |χ| * ‖Q‖ * ‖V‖ / ϑ) ^ 2 := by positivity
  have s5 : 0 ≤ ϑ * (γ * |χ| * |F| * ‖V‖ - 3 / 2 * |c| * ‖V‖ / ϑ) ^ 2 := by positivity
  have s6 : 0 ≤ ϑ * (γ * |χ| * |F| * ‖V‖ - 3 / 4 * |χ| * |B| * ‖V‖ / ϑ) ^ 2 := by positivity
  have s7 : 0 ≤ ϑ * (γ * |χ| * |F| * ‖V‖ - 3 / 2 * |χ| * ‖Q‖ * ‖V‖ / ϑ) ^ 2 := by positivity
  have r1 : 0 ≤ γ ^ 2 * ϑ * (|χ| ^ 2 * |F| ^ 2 * ‖V‖ ^ 2) := by positivity
  have r2 : 0 ≤ |χ| ^ 2 * |B| ^ 2 * ‖V‖ ^ 2 / ϑ := by positivity
  have r3 : 0 ≤ |χ| ^ 2 * ‖Q‖ ^ 2 * ‖V‖ ^ 2 / ϑ := by positivity
  have r4 : 0 ≤ |c| ^ 2 * ‖V‖ ^ 2 / ϑ := by positivity
  rw [← sq_abs χ] at t1 t2 t3 t4 t5 t6
  rw [← sq_abs F] at t6
  rw [← sq_abs χ, ← sq_abs F, ← sq_abs B, ← sq_abs c]
  have e1 : ϑ / 8 * (|χ| * ‖v‖ - 20 * γ * |χ| * |F| * ‖V‖) ^ 2 =
      ϑ / 8 * (|χ| ^ 2 * ‖v‖ ^ 2) - 5 * γ * ϑ * (|χ| ^ 2 * |F| * (‖V‖ * ‖v‖)) +
        50 * (γ ^ 2 * ϑ * (|χ| ^ 2 * |F| ^ 2 * ‖V‖ ^ 2)) := by ring
  have e2 : ϑ / 8 * (|χ| * ‖v‖ - 12 * |c| * ‖V‖ / ϑ) ^ 2 =
      ϑ / 8 * (|χ| ^ 2 * ‖v‖ ^ 2) - 3 * (|χ| * |c| * (‖V‖ * ‖v‖)) +
        18 * (|c| ^ 2 * ‖V‖ ^ 2 / ϑ) := by field_simp; ring
  have e3 : ϑ / 8 * (|χ| * ‖v‖ - 6 * |χ| * |B| * ‖V‖ / ϑ) ^ 2 =
      ϑ / 8 * (|χ| ^ 2 * ‖v‖ ^ 2) - 3 / 2 * (|χ| ^ 2 * |B| * (‖V‖ * ‖v‖)) +
        9 / 2 * (|χ| ^ 2 * |B| ^ 2 * ‖V‖ ^ 2 / ϑ) := by field_simp; ring
  have e4 : ϑ / 8 * (|χ| * ‖v‖ - 4 * |χ| * ‖Q‖ * ‖V‖ / ϑ) ^ 2 =
      ϑ / 8 * (|χ| ^ 2 * ‖v‖ ^ 2) - |χ| ^ 2 * ‖Q‖ * (‖V‖ * ‖v‖) +
        2 * (|χ| ^ 2 * ‖Q‖ ^ 2 * ‖V‖ ^ 2 / ϑ) := by field_simp; ring
  have e5 : ϑ * (γ * |χ| * |F| * ‖V‖ - 3 / 2 * |c| * ‖V‖ / ϑ) ^ 2 =
      γ ^ 2 * ϑ * (|χ| ^ 2 * |F| ^ 2 * ‖V‖ ^ 2) - 3 * γ * (|χ| * |c| * |F| * ‖V‖ ^ 2) +
        9 / 4 * (|c| ^ 2 * ‖V‖ ^ 2 / ϑ) := by field_simp; ring
  have e6 : ϑ * (γ * |χ| * |F| * ‖V‖ - 3 / 4 * |χ| * |B| * ‖V‖ / ϑ) ^ 2 =
      γ ^ 2 * ϑ * (|χ| ^ 2 * |F| ^ 2 * ‖V‖ ^ 2) - 3 / 2 * γ * (|χ| ^ 2 * |B| * |F| * ‖V‖ ^ 2) +
        9 / 16 * (|χ| ^ 2 * |B| ^ 2 * ‖V‖ ^ 2 / ϑ) := by field_simp; ring
  have e7 : ϑ * (γ * |χ| * |F| * ‖V‖ - 3 / 2 * |χ| * ‖Q‖ * ‖V‖ / ϑ) ^ 2 =
      γ ^ 2 * ϑ * (|χ| ^ 2 * |F| ^ 2 * ‖V‖ ^ 2) - 3 * γ * (|χ| ^ 2 * ‖Q‖ * |F| * ‖V‖ ^ 2) +
        9 / 4 * (|χ| ^ 2 * ‖Q‖ ^ 2 * ‖V‖ ^ 2 / ϑ) := by field_simp; ring
  have e8 : |χ| ^ 2 * ‖V‖ ^ 2 * (D * (A * B) - 60 * γ ^ 2 * ϑ * |F| ^ 2 - 6 * |B| ^ 2 / ϑ -
      5 * ‖Q‖ ^ 2 / ϑ) - ‖V‖ ^ 2 * (21 * |c| ^ 2 / ϑ + 2 * D * χ * (A * c)) =
      (|χ| ^ 2 * (D * (A * B)) - 2 * D * χ * (A * c)) * ‖V‖ ^ 2 -
      60 * (γ ^ 2 * ϑ * (|χ| ^ 2 * |F| ^ 2 * ‖V‖ ^ 2)) - 6 * (|χ| ^ 2 * |B| ^ 2 * ‖V‖ ^ 2 / ϑ) -
      5 * (|χ| ^ 2 * ‖Q‖ ^ 2 * ‖V‖ ^ 2 / ϑ) - 21 * (|c| ^ 2 * ‖V‖ ^ 2 / ϑ) := by ring
  rw [e8]
  rw [e1] at s1
  rw [e2] at s2
  rw [e3] at s3
  rw [e4] at s4
  rw [e5] at s5
  rw [e6] at s6
  rw [e7] at s7
  linarith

variable [Fintype ι] (hD : 0 ≤ D)

include he hϑ h0 hP hδ hγ hD in
/-- **The lower bound for the turned energy form.** Here `A` is the radial field, `B` the gradient
of the weight in the exponent, `F` the gradient of the real function `f` and `c` the gradient of the
cutoff `χ`. If the errors are at most half of the gain `D ∑ Aₚ Bₚ`, half of the gain remains. -/
theorem re_turnedForm_ge {a R Q v : ι → ℂ} {V w : ℂ} {A F B c : ι → ℝ} {χ ν ω : ℝ}
    (ha : ∀ p, IsTurnCoeff e (a p)) (hR : ∀ p, a p * P * R p = A p) (hAR : ∑ p, A p * R p = P)
    (hAF : ∑ p, A p * F p = ν) (hν : 0 ≤ ν) (hAQ : ∑ p, Q p * A p = 0) (hw : ‖w‖ ≤ ω)
    (habs : 60 * γ ^ 2 * ϑ * ∑ p, F p ^ 2 + 6 * (∑ p, B p ^ 2) / ϑ + 5 * (∑ p, ‖Q p‖ ^ 2) / ϑ +
      3 * ω + 2 * γ * D * ν * δ ≤ D / 2 * ∑ p, A p * B p) :
    ‖V‖ ^ 2 * (χ ^ 2 * (D / 2 * ∑ p, A p * B p) - 21 * (∑ p, c p ^ 2) / ϑ -
      2 * D * χ * ∑ p, A p * c p) ≤
    (∑ p, a p * ((((2 * χ * c p - χ ^ 2 * B p : ℝ) : ℂ) * P + (χ : ℂ) ^ 2 * Q p) * conj V +
      (χ : ℂ) ^ 2 * P * ((D * R p - γ * e * F p) * conj V + conj (v p))) *
        (v p - (D * R p - γ * e * F p) * V) +
      (χ : ℂ) ^ 2 * P * (2 * (w - γ * D * ν) + D ^ 2) * (V * conj V)).re := by
  have hPn := norm_near_unit_le he hϑ hP hδ
  have hP0 : P ≠ 0 := norm_pos_iff.1 (by linarith [half_le_norm_near_unit he hϑ hP hδ])
  have hVV : V * conj V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; rfl
  rw [Finset.sum_congr rfl fun p _ => turned_term_eq (e := e) (D := D) (γ := γ) (Q := Q p)
    (V := V) (v := v p) (F := F p) (B := B p) (c := c p) (χ := χ) hP0 (hR p)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- The two last sums are known.
  have e1 : ∑ p, (χ : ℂ) ^ 2 * D * (Q p * A p * P⁻¹) * (V * conj V) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hAQ]
    ring
  have e2 : ∑ p, (χ : ℂ) ^ 2 * (D ^ 2 * (A p * R p) - 2 * D * γ * e * (A p * F p)) *
      (V * conj V) = (χ : ℂ) ^ 2 * (D ^ 2 * P - 2 * D * γ * e * ν) * (V * conj V) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hAR, ← hAF]
    push_cast
    rfl
  rw [e1, e2, sub_zero, sub_add_eq_add_sub, add_sub_assoc, Complex.add_re, Complex.re_sum]
  have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
    re_turned_term_ge (V := V) (Q := Q p) (v := v p) (A := A p) (F := F p) (B := B p) (c := c p)
      (χ := χ) (D := D) he hϑ h0 hP hδ hγ (ha p)
  have e3 : (χ : ℂ) ^ 2 * P * (2 * (w - γ * D * ν) + D ^ 2) * (V * conj V) -
      (χ : ℂ) ^ 2 * (D ^ 2 * P - 2 * D * γ * e * ν) * (V * conj V) =
      ((χ ^ 2 * ‖V‖ ^ 2 : ℝ) : ℂ) * (2 * P * w - ((2 * γ * D * ν : ℝ) : ℂ) * (P - e)) := by
    rw [hVV]
    push_cast
    ring
  have h2 : -(χ ^ 2 * ‖V‖ ^ 2 * (3 * ω + 2 * γ * D * ν * δ)) ≤
      (((χ ^ 2 * ‖V‖ ^ 2 : ℝ) : ℂ) * (2 * P * w - ((2 * γ * D * ν : ℝ) : ℂ) * (P - e))).re := by
    rw [Complex.re_ofReal_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_le.1 ((Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_))).1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖P‖ * ‖w‖ ≤ 3 / 2 * ω := by gcongr
    have h4 : 2 * γ * D * ν * ‖P - e‖ ≤ 2 * γ * D * ν * δ := by gcongr
    simp only [Complex.norm_ofNat]
    linarith
  rw [e3]
  refine le_trans ?_ (add_le_add h1 h2)
  have e4 : ∑ p, (χ ^ 2 * ‖V‖ ^ 2 * (D * (A p * B p) - 60 * γ ^ 2 * ϑ * F p ^ 2 -
      6 * B p ^ 2 / ϑ - 5 * ‖Q p‖ ^ 2 / ϑ) - ‖V‖ ^ 2 * (21 * c p ^ 2 / ϑ +
      2 * D * χ * (A p * c p))) = χ ^ 2 * ‖V‖ ^ 2 * (D * (∑ p, A p * B p) -
      60 * γ ^ 2 * ϑ * (∑ p, F p ^ 2) - 6 * (∑ p, B p ^ 2) / ϑ - 5 * (∑ p, ‖Q p‖ ^ 2) / ϑ) -
      ‖V‖ ^ 2 * (21 * (∑ p, c p ^ 2) / ϑ + 2 * D * χ * ∑ p, A p * c p) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [e4]
  have h5 : 0 ≤ χ ^ 2 * ‖V‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left habs h5]

end Estimate

end MolecularGround
