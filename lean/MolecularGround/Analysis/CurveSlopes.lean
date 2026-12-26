module

public import MolecularGround.Analysis.ContinuationSteps
public import MolecularGround.Analysis.CurveFamily

/-!
# Slopes of the curve and the Coulomb energy

The difference of two points of the curve `s ↦ s + z a(s) + ζ b(s)` is the difference of the
parameters times a complex slope. For `z` near the segment from `0` to `-iT` and small `ζ` the
squares of all these slopes lie in one half-plane (`IsTame`). So the sum of the squares of three
differences stays away from the negative numbers, its inverse square root is holomorphic in `z` and
`ζ`, and it is at most a constant times the inverse distance of the parameters.
-/

open Set Metric
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Slopes in one half-plane -/

/-- The square of `a`, times `1 + iκ`, has the real part at least `1 / 2`. -/
structure IsTame (κ : ℝ) (a : ℂ) : Prop where
  half_le : 1 / 2 ≤ ((1 + κ * Complex.I) * a ^ 2).re
  norm_le : ‖a‖ ≤ 2 * (1 + κ)

lemma norm_one_add_mul_I_le {κ : ℝ} (hκ : 0 ≤ κ) : ‖1 + κ * Complex.I‖ ≤ 1 + κ := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hκ]

/-- The slopes `1 + z m + ζ m'` are tame if `z` is near the segment. -/
lemma isTame_slope {C T ρ r L m m' : ℝ} {z ζ : ℂ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hz : z ∈ stadium ρ (-Complex.I) T) (hζ : ‖ζ‖ ≤ r) (hm : 0 ≤ m) (hmC : m ≤ C) (hm' : |m'| ≤ L)
    (h : 8 * (1 + C * T) ^ 2 * (ρ * C + r * L) ≤ 1) : IsTame (C * T) (1 + z * m + ζ * m') := by
  obtain ⟨s, hs, hsT, hzs⟩ := exists_of_mem_stadium hT hz
  set κ := C * T with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hC hT
  set τ := s * m with hτ
  have hτ0 : 0 ≤ τ := mul_nonneg hs hm
  have hτκ : τ ≤ κ := by
    rw [hτ, hκ, mul_comm C]
    exact mul_le_mul hsT hmC hm hT
  set e : ℂ := (z - s • -Complex.I) * m + ζ * m' with he
  have h1 : 1 + z * m + ζ * m' = 1 - τ * Complex.I + e := by
    rw [he, hτ, Complex.real_smul]
    push_cast
    ring
  have h2 : ‖e‖ ≤ ρ * C + r * L := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
      exact mul_le_mul hzs.le hmC hm ((norm_nonneg _).trans hzs.le)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hζ hm' (abs_nonneg _) ((norm_nonneg _).trans hζ)
  have h3 : ‖1 - τ * Complex.I‖ ≤ 1 + κ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ0]
    linarith
  have h4 : 8 * (1 + κ) ^ 2 * ‖e‖ ≤ 1 := (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h
  have h5 : ‖e‖ ≤ 1 := by nlinarith [norm_nonneg e, sq_nonneg κ]
  rw [h1]
  refine ⟨?_, ?_⟩
  · have h6 : (1 + κ * Complex.I) * (1 - τ * Complex.I + e) ^ 2 =
        ((1 - τ ^ 2 + 2 * κ * τ : ℝ) : ℂ) + ((κ - κ * τ ^ 2 - 2 * τ : ℝ) : ℂ) * Complex.I +
          (1 + κ * Complex.I) * (2 * (1 - τ * Complex.I) * e + e ^ 2) := by
      push_cast
      linear_combination (τ ^ 2 - 2 * κ * τ : ℂ) * Complex.I_sq + (κ * τ ^ 2 * Complex.I) *
        Complex.I_sq
    have h7 : ‖(1 + κ * Complex.I) * (2 * (1 - τ * Complex.I) * e + e ^ 2)‖ ≤ 1 / 2 := by
      have h8 : ‖2 * (1 - τ * Complex.I) * e + e ^ 2‖ ≤ 3 * (1 + κ) * ‖e‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        nlinarith [norm_nonneg e, mul_le_mul_of_nonneg_right h3 (norm_nonneg e)]
      rw [norm_mul]
      calc _ ≤ (1 + κ) * (3 * (1 + κ) * ‖e‖) := mul_le_mul (norm_one_add_mul_I_le hκ0) h8
            (norm_nonneg _) (by linarith)
        _ ≤ 1 / 2 := by nlinarith [norm_nonneg e, mul_nonneg (sq_nonneg (1 + κ)) (norm_nonneg e)]
    rw [h6, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
    have h8 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h7)).1
    nlinarith
  · refine (norm_add_le _ _).trans ?_
    linarith

namespace IsTame

variable {κ : ℝ} {a : ℂ}

lemma ne_zero (h : IsTame κ a) : a ≠ 0 := by
  rintro rfl
  have := h.half_le
  norm_num at this

/-- The inverse square has a positive real part after a rotation. -/
lemma le_re_inv (h : IsTame κ a) :
    1 / (32 * (1 + κ) ^ 4) ≤ (star (1 + κ * Complex.I) * (a ^ 2)⁻¹).re := by
  have h1 : 0 < ‖a‖ := norm_pos_iff.2 h.ne_zero
  have h2 : star (1 + κ * Complex.I) * (a ^ 2)⁻¹ =
      ((‖a‖ ^ 4)⁻¹ : ℝ) * star ((1 + κ * Complex.I) * a ^ 2) := by
    rw [Complex.inv_def, star_mul, Complex.normSq_eq_norm_sq, norm_pow]
    push_cast
    rw [← pow_mul]
    simp only [RCLike.star_def]
    ring
  rw [h2, Complex.re_ofReal_mul, RCLike.star_def, Complex.conj_re, ← div_eq_inv_mul]
  have h3 : ‖a‖ ^ 4 ≤ (2 * (1 + κ)) ^ 4 := pow_le_pow_left₀ h1.le h.norm_le 4
  have h4 : (2 * (1 + κ)) ^ 4 = 16 * (1 + κ) ^ 4 := by ring
  rw [div_le_div_iff₀ (by linarith [pow_pos h1 4])
    (by positivity), one_mul]
  have h4 := h.half_le
  nlinarith [pow_pos h1 4, show (2 * (1 + κ)) ^ 4 = 16 * (1 + κ) ^ 4 by ring,
    mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 32 * (1 + κ) ^ 4)]

lemma norm_inv_sq_le (h : IsTame κ a) (hκ : 0 ≤ κ) : ‖a⁻¹‖ ^ 2 ≤ 2 * (1 + κ) := by
  have h1 : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 h.ne_zero) 2
  have h2 : 1 / 2 ≤ (1 + κ) * ‖a‖ ^ 2 := by
    refine (h.half_le.trans (Complex.re_le_norm _)).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_one_add_mul_I_le hκ) h1.le
  rw [norm_inv, inv_pow, inv_le_iff_one_le_mul₀ h1]
  linarith

end IsTame

/-! ## Inverse distances -/

/-- The sum of the squares of three numbers `aₖ qₖ` with tame `aₖ` and real `qₖ`. -/
lemma re_sum_sq_ge {κ : ℝ} {a : Fin 3 → ℂ} (ha : ∀ k, IsTame κ (a k)) (q : Fin 3 → ℝ) :
    1 / 2 * ∑ k, q k ^ 2 ≤ ((1 + κ * Complex.I) * ∑ k, (a k * q k) ^ 2).re := by
  rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : (1 + κ * Complex.I) * (a k * q k) ^ 2 =
      ((q k ^ 2 : ℝ) : ℂ) * ((1 + κ * Complex.I) * a k ^ 2) := by
    push_cast
    ring
  rw [h1, Complex.re_ofReal_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (ha k).half_le (sq_nonneg _)

/-- **The inverse distance of two points of the curve.** -/
lemma norm_inverse_root_le {κ : ℝ} (hκ : 0 ≤ κ) {a : Fin 3 → ℂ} (ha : ∀ k, IsTame κ (a k))
    (q : Fin 3 → ℝ) :
    (∑ k, (a k * q k) ^ 2 = 0 ∧ (∀ k, q k = 0) ∨ ∑ k, (a k * q k) ^ 2 ∈ Complex.slitPlane) ∧
      ‖(∑ k, (a k * q k) ^ 2) ^ (-(1 / 2) : ℂ)‖ ≤ 2 * (1 + κ) * (√(∑ k, q k ^ 2))⁻¹ := by
  have h1 := re_sum_sq_ge ha q
  set S := ∑ k, (a k * q k) ^ 2 with hS
  have h0 : 0 ≤ ∑ k, q k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases h0.eq_or_lt with h2 | h2
  · have h3 : ∀ k, q k = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (q k)).1 h2.symm k
        (Finset.mem_univ k)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h4 : S = 0 := by simp [hS, h3]
    refine ⟨.inl ⟨h4, h3⟩, ?_⟩
    rw [h4, Complex.zero_cpow (by norm_num), norm_zero]
    positivity
  · have h3 : S ∈ Complex.slitPlane := by
      by_contra h4
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h4
      have h5 : ((1 + κ * Complex.I) * S).re = S.re := by
        simp [Complex.add_re, Complex.mul_re, h4.2]
      linarith
    refine ⟨.inr h3, ?_⟩
    have hS0 : S ≠ 0 := Complex.slitPlane_ne_zero h3
    have h4 : 1 / 2 * ∑ k, q k ^ 2 ≤ (1 + κ) * ‖S‖ := by
      refine (h1.trans (Complex.re_le_norm _)).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_one_add_mul_I_le hκ) (norm_nonneg _)
    have h5 : ‖S ^ (-(1 / 2) : ℂ)‖ = (√‖S‖)⁻¹ := by
      rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
        Real.rpow_neg (norm_nonneg _), Real.sqrt_eq_rpow]
    rw [h5, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hS0))
      (Real.sqrt_pos.2 h2), one_mul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    nlinarith [norm_nonneg S, mul_nonneg hκ (norm_nonneg S),
      mul_nonneg (mul_nonneg hκ hκ) (norm_nonneg S)]

/-! ## The curve -/

/-- The point `s + z a(s) + ζ b(s)`. -/
def bentPoint (a b : ℝ → ℝ) (w : ℂ × ℂ) (s : ℝ) : ℂ := s + w.1 * a s + w.2 * b s

/-- The derivative `1 + z a'(s) + ζ b'(s)`. -/
def bentSpeed (a b : ℝ → ℝ) (w : ℂ × ℂ) (s : ℝ) : ℂ := 1 + w.1 * deriv a s + w.2 * deriv b s

/-- The second derivative `z a''(s) + ζ b''(s)`. -/
def bentSecond (a b : ℝ → ℝ) (w : ℂ × ℂ) (s : ℝ) : ℂ :=
  w.1 * deriv (deriv a) s + w.2 * deriv (deriv b) s

lemma bentPoint_slope (σ : ℝ → ℝ) (t s : ℝ) :
    bentPoint σ 0 (-(t * Complex.I), 0) s = curvePoint σ t s := by
  simp only [bentPoint, curvePoint]
  ring

lemma bentSpeed_slope (σ : ℝ → ℝ) (t s : ℝ) :
    bentSpeed σ 0 (-(t * Complex.I), 0) s = curveSpeed σ t s := by
  simp only [bentSpeed, curveSpeed]
  ring

lemma bentSecond_slope (σ : ℝ → ℝ) (t s : ℝ) :
    bentSecond σ 0 (-(t * Complex.I), 0) s / curveSpeed σ t s = curveDrift σ t s := by
  rw [curveDrift, bentSecond]
  congr 1
  ring

/-- The functions `a` and `b` of the curve, and the set of the parameters `z` and `ζ`. -/
structure IsBend (C L Y T ρ r : ℝ) (a b : ℝ → ℝ) : Prop where
  smooth_left : ContDiff ℝ ∞ a
  smooth_right : ContDiff ℝ ∞ b
  zero_left : ∀ s, |s| ≤ Y → a s = 0
  zero_right : ∀ s, |s| ≤ Y → b s = 0
  deriv_nonneg : ∀ s, 0 ≤ deriv a s
  deriv_le : ∀ s, deriv a s ≤ C
  abs_deriv_le : ∀ s, |deriv b s| ≤ L
  second_left : ∀ s, |deriv (deriv a) s| ≤ C / Y
  second_right : ∀ s, |deriv (deriv b) s| ≤ L
  C_nonneg : 0 ≤ C
  T_nonneg : 0 ≤ T
  ρ_le : ρ ≤ 1
  small : 8 * (1 + C * T) ^ 2 * (ρ * C + r * L) ≤ 1

lemma IsSlope.nonneg {C Y : ℝ} {σ : ℝ → ℝ} (h : IsSlope C Y σ) : 0 ≤ C :=
  (h.deriv_nonneg 0).trans (h.deriv_le 0)

/-- A slope alone is a curve of this kind. -/
lemma IsSlope.isBend {C L Y T ρ r : ℝ} {σ : ℝ → ℝ} (h : IsSlope C Y σ) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hρ : ρ ≤ 1) (hsmall : 8 * (1 + C * T) ^ 2 * (ρ * C + r * L) ≤ 1) :
    IsBend C L Y T ρ r σ 0 where
  smooth_left := h.smooth
  smooth_right := contDiff_const
  zero_left := h.zero
  zero_right _ _ := rfl
  deriv_nonneg := h.deriv_nonneg
  deriv_le := h.deriv_le
  abs_deriv_le s := by simpa using hL
  second_left := h.second_le
  second_right s := by simpa using hL
  C_nonneg := h.nonneg
  T_nonneg := hT
  ρ_le := hρ
  small := hsmall

/-- The parameters `(z, ζ)`. -/
def bendDomain (T ρ r : ℝ) : Set (ℂ × ℂ) := stadium ρ (-Complex.I) T ×ˢ ball 0 r

namespace IsBend

variable {C L Y T ρ r : ℝ} {a b : ℝ → ℝ} {w : ℂ × ℂ}

lemma isTame_speed (h : IsBend C L Y T ρ r a b) (hw : w ∈ bendDomain T ρ r) (s : ℝ) :
    IsTame (C * T) (bentSpeed a b w s) :=
  isTame_slope h.C_nonneg h.T_nonneg hw.1 (mem_ball_zero_iff.1 hw.2).le (h.deriv_nonneg s)
    (h.deriv_le s) (h.abs_deriv_le s) h.small

/-- The difference of two points of the curve is a tame multiple of the difference of the
parameters. -/
lemma exists_slope (h : IsBend C L Y T ρ r a b) (s s' : ℝ) : ∃ m m' : ℝ,
    (∀ w, bentPoint a b w s - bentPoint a b w s' = (1 + w.1 * m + w.2 * m') * ((s - s' : ℝ) : ℂ)) ∧
      ∀ w ∈ bendDomain T ρ r, IsTame (C * T) (1 + w.1 * m + w.2 * m') := by
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ : ∃ m m' : ℝ, 0 ≤ m ∧ m ≤ C ∧ |m'| ≤ L ∧
      a s - a s' = m * (s - s') ∧ b s - b s' = m' * (s - s') := by
    have ha := h.smooth_left.differentiable (by simp)
    have hb := h.smooth_right.differentiable (by simp)
    have key : ∀ {f : ℝ → ℝ}, Differentiable ℝ f → ∀ x y : ℝ, x < y →
        ∃ c, f x - f y = deriv f c * (x - y) := fun hf x y hxy => by
      obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope _ hxy hf.continuous.continuousOn
        hf.differentiableOn
      refine ⟨c, ?_⟩
      rw [hc]
      field_simp [sub_ne_zero.2 hxy.ne']
      ring
    have key' : ∀ {f : ℝ → ℝ}, Differentiable ℝ f → ∃ c, f s - f s' = deriv f c * (s - s') :=
      fun hf => by
        rcases lt_trichotomy s s' with h1 | rfl | h1
        · exact key hf s s' h1
        · exact ⟨s, by simp⟩
        · obtain ⟨c, hc⟩ := key hf s' s h1
          exact ⟨c, by linear_combination -hc⟩
    obtain ⟨c, hc⟩ := key' ha
    obtain ⟨c', hc'⟩ := key' hb
    exact ⟨_, _, h.deriv_nonneg c, h.deriv_le c, h.abs_deriv_le c', hc, hc'⟩
  refine ⟨m, m', fun w => ?_, fun w hw => isTame_slope h.C_nonneg h.T_nonneg hw.1
    (mem_ball_zero_iff.1 hw.2).le h1 h2 h3 h.small⟩
  have h6 := congrArg (Complex.ofReal) h4
  have h7 := congrArg (Complex.ofReal) h5
  push_cast at h6 h7 ⊢
  rw [bentPoint, bentPoint]
  linear_combination w.1 * h6 + w.2 * h7

/-- **The inverse distance of two points of the curve** is holomorphic and bounded by the inverse
distance of the parameters. -/
lemma inverseDistance (h : IsBend C L Y T ρ r a b) (x y : Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun w => complexInverseDistance (fun k => bentPoint a b w (x k))
      fun k => bentPoint a b w (y k)) (bendDomain T ρ r) ∧
    ∀ w ∈ bendDomain T ρ r, ‖complexInverseDistance (fun k => bentPoint a b w (x k))
      fun k => bentPoint a b w (y k)‖ ≤ 2 * (1 + C * T) * (√(∑ k, (x k - y k) ^ 2))⁻¹ := by
  choose m m' h1 h2 using fun k => h.exists_slope (x k) (y k)
  have h3 : ∀ w, ∑ k, (bentPoint a b w (x k) - bentPoint a b w (y k)) ^ 2 =
      ∑ k, ((1 + w.1 * m k + w.2 * m' k) * ((x k - y k : ℝ) : ℂ)) ^ 2 := fun w => by
    simp only [h1]
  have h4 := fun w hw => norm_inverse_root_le (mul_nonneg h.C_nonneg h.T_nonneg)
    (fun k => h2 k w hw) fun k => x k - y k
  simp only [complexInverseDistance, h3]
  refine ⟨?_, fun w hw => (h4 w hw).2⟩
  by_cases hxy : ∀ k, x k - y k = 0
  · simp only [hxy, Complex.ofReal_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact differentiableOn_const _
  · refine fun w hw => DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.cpow_const (by fun_prop) ?_
    exact (h4 w hw).1.resolve_left fun h5 => hxy h5.2

end IsBend

end MolecularGround
