module

public import Mathlib

/-!
# The radius with one complex coordinate

For a complex number `w` with positive real part and a real number `s`, the root `R = √(w² + s²)` in
the right half-plane is close to `w` when `s` is small compared with `|w|`.
-/

open Set

@[expose] public noncomputable section

namespace MolecularGround

/-- The root of `w² + s²` with positive real part. -/
def complexRadius (w : ℂ) (s : ℝ) : ℂ := Complex.exp (Complex.log (w ^ 2 + (s : ℂ) ^ 2) / 2)

variable {w : ℂ} {s : ℝ}

lemma sq_add_sq_mem_slitPlane (hw : 0 < w.re) (s : ℝ) :
    w ^ 2 + (s : ℂ) ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have h1 : (w ^ 2 + (s : ℂ) ^ 2).re = w.re ^ 2 - w.im ^ 2 + s ^ 2 := by
    simp [sq]
  have h2 : (w ^ 2 + (s : ℂ) ^ 2).im = 2 * w.re * w.im := by
    simp [sq]
    ring
  rw [h1, h2]
  by_cases h : w.im = 0
  · left
    rw [h]
    nlinarith [pow_pos hw 2, sq_nonneg s]
  · right
    positivity

lemma complexRadius_sq (hw : 0 < w.re) (s : ℝ) : complexRadius w s ^ 2 = w ^ 2 + (s : ℂ) ^ 2 := by
  rw [complexRadius, ← Complex.exp_nat_mul]
  have h1 : ((2 : ℕ) : ℂ) * (Complex.log (w ^ 2 + (s : ℂ) ^ 2) / 2) =
      Complex.log (w ^ 2 + (s : ℂ) ^ 2) := by
    push_cast
    ring
  rw [h1, Complex.exp_log (Complex.slitPlane_ne_zero (sq_add_sq_mem_slitPlane hw s))]

lemma complexRadius_re_pos (hw : 0 < w.re) (s : ℝ) : 0 < (complexRadius w s).re := by
  rw [complexRadius, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := Complex.mem_slitPlane_iff_arg.1 (sq_add_sq_mem_slitPlane hw s)
  have h2 := Complex.arg_mem_Ioc (w ^ 2 + (s : ℂ) ^ 2)
  have h3 : (Complex.log (w ^ 2 + (s : ℂ) ^ 2) / 2).im = (w ^ 2 + (s : ℂ) ^ 2).arg / 2 := by
    simp [Complex.log_im]
  rw [h3]
  exact ⟨by linarith [h2.1], by linarith [lt_of_le_of_ne h2.2 h1.1]⟩

lemma complexRadius_ofReal {a : ℝ} (ha : 0 < a) (s : ℝ) :
    complexRadius a s = Real.sqrt (a ^ 2 + s ^ 2) := by
  have h1 : (a : ℂ) ^ 2 + (s : ℂ) ^ 2 = ((a ^ 2 + s ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (0 : ℝ) < a ^ 2 + s ^ 2 := by positivity
  rw [complexRadius, h1, ← Complex.ofReal_log h2.le, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos h2]
  push_cast
  congr 1
  ring

/-- The root and `w` lie in the same quarter of the plane. -/
lemma complexRadius_im_mul (hw : 0 < w.re) (s : ℝ) :
    (complexRadius w s).re * (complexRadius w s).im = w.re * w.im := by
  have h1 := congrArg Complex.im (complexRadius_sq hw s)
  simp [sq] at h1
  linarith

lemma norm_add_complexRadius_sq (hw : 0 < w.re) (s : ℝ) :
    ‖complexRadius w s‖ ^ 2 + ‖w‖ ^ 2 ≤ ‖complexRadius w s + w‖ ^ 2 := by
  set R := complexRadius w s with hR
  have h1 := complexRadius_re_pos hw s
  have h2 := complexRadius_im_mul hw s
  rw [← hR] at h1 h2
  have h3 : 0 ≤ R.im * w.im := by
    have h4 : 0 ≤ R.re * (R.im * w.im) := by
      rw [← mul_assoc, h2]
      nlinarith [mul_self_nonneg w.im]
    exact nonneg_of_mul_nonneg_right h4 h1
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [mul_pos h1 hw]

lemma norm_le_norm_add_complexRadius (hw : 0 < w.re) (s : ℝ) : ‖w‖ ≤ ‖complexRadius w s + w‖ := by
  have h1 := norm_add_complexRadius_sq hw s
  nlinarith [norm_nonneg w, norm_nonneg (complexRadius w s + w), sq_nonneg ‖complexRadius w s‖]

lemma complexRadius_sub_mul (hw : 0 < w.re) (s : ℝ) :
    (complexRadius w s - w) * (complexRadius w s + w) = (s : ℂ) ^ 2 := by
  linear_combination complexRadius_sq hw s

lemma norm_complexRadius_sub_le (hw : 0 < w.re) (s : ℝ) :
    ‖complexRadius w s - w‖ ≤ s ^ 2 / ‖w‖ := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at hw
  have h1 := congrArg norm (complexRadius_sub_mul hw s)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  rw [le_div_iff₀ h0, ← h1]
  gcongr
  exact norm_le_norm_add_complexRadius hw s

lemma re_complexRadius_sub (hw : 0 < w.re) (s : ℝ) :
    ((complexRadius w s).re - w.re) * ‖complexRadius w s + w‖ ^ 2 =
      s ^ 2 * ((complexRadius w s).re + w.re) := by
  have h1 := complexRadius_sub_mul hw s
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, sq, Complex.ofReal_re, Complex.ofReal_im] at h2 h3 ⊢
  linear_combination ((complexRadius w s).re + w.re) * h2 + ((complexRadius w s).im + w.im) * h3

lemma re_le_re_complexRadius (hw : 0 < w.re) (s : ℝ) : w.re ≤ (complexRadius w s).re := by
  have h1 := re_complexRadius_sub hw s
  have h2 := complexRadius_re_pos hw s
  have h3 : 0 < ‖complexRadius w s + w‖ ^ 2 := by
    have : complexRadius w s + w ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    positivity
  have h4 : 0 ≤ ((complexRadius w s).re - w.re) * ‖complexRadius w s + w‖ ^ 2 := by
    rw [h1]
    positivity
  linarith [nonneg_of_mul_nonneg_left h4 h3]

/-- The real part of the root exceeds `Re w` by little when `w` is close to the imaginary axis. -/
lemma re_complexRadius_le (hw : 0 < w.re) (hs : 2 * s ^ 2 ≤ ‖w‖ ^ 2) :
    (complexRadius w s).re ≤ w.re + 4 * s ^ 2 * w.re / ‖w‖ ^ 2 := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at hw
  have h1 := re_complexRadius_sub hw s
  have h2 := re_le_re_complexRadius hw s
  have h3 := norm_le_norm_add_complexRadius hw s
  have h4 : ((complexRadius w s).re - w.re) * ‖w‖ ^ 2 ≤
      s ^ 2 * ((complexRadius w s).re + w.re) := by
    rw [← h1]
    gcongr
  have h5 : (complexRadius w s).re ≤ 3 * w.re := by
    have h6 : ((complexRadius w s).re - w.re) * ‖w‖ ^ 2 ≤
        ‖w‖ ^ 2 / 2 * ((complexRadius w s).re + w.re) :=
      h4.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h7 : 0 < ‖w‖ ^ 2 := by positivity
    nlinarith
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  refine h4.trans ?_
  nlinarith [sq_nonneg s]

lemma differentiableAt_complexRadius (s : ℝ) (hw : 0 < w.re) :
    DifferentiableAt ℂ (fun w => complexRadius w s) w :=
  ((DifferentiableAt.clog (f := fun w : ℂ => w ^ 2 + (s : ℂ) ^ 2) (by fun_prop)
    (sq_add_sq_mem_slitPlane hw s)).div_const 2).cexp

lemma continuousAt_complexRadius (hw : 0 < w.re) :
    ContinuousAt (fun p : ℂ × ℝ => complexRadius p.1 p.2) (w, s) := by
  unfold complexRadius
  refine (ContinuousAt.div_const (ContinuousAt.clog (by fun_prop) ?_) _).cexp
  exact sq_add_sq_mem_slitPlane hw s

end MolecularGround
