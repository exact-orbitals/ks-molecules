module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The kernel `x^{w-1} / Γ(w)`

The transform `s^{-w} ↦ x^{w-1} / Γ(w)` turns a logarithm `log s` into the derivative `-d/dw`. Here
are the functions `(-d/dw)ᵃ (x^{w-1} / Γ(w))`, the rule that corresponds to `∂/∂s`, and a bound for
large `w`.
-/

open Filter Topology Metric
open scoped Nat

@[expose] public noncomputable section

namespace MolecularGround

/-- The function `(-d/dw)ᵃ (x^{w-1} / Γ(w))` of `w`. -/
def powerKernel (x : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun w => x ^ (w - 1) * (Complex.Gamma w)⁻¹
  | a + 1 => fun w => -deriv (powerKernel x a) w

variable {x : ℂ}

theorem differentiable_powerKernel (hx : x ≠ 0) : ∀ a, Differentiable ℂ (powerKernel x a)
  | 0 => ((differentiable_id.sub_const 1).const_cpow (Or.inl hx)).mul
      Complex.differentiable_one_div_Gamma
  | a + 1 => (differentiable_powerKernel hx a).deriv.neg

/-- The rule for `∂/∂s`. -/
theorem mul_powerKernel (hx : x ≠ 0) : ∀ (a : ℕ) (w : ℂ), x * powerKernel x a w =
    w * powerKernel x a (w + 1) - a * powerKernel x (a - 1) (w + 1)
  | 0, w => by
    have h : x ^ (w + 1 - 1) = x * x ^ (w - 1) := by
      rw [show w + 1 - 1 = w - 1 + 1 by ring, Complex.cpow_add _ _ hx, Complex.cpow_one, mul_comm]
    simp only [powerKernel, h, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one w]
    push_cast
    ring
  | a + 1, w => by
    have hd := differentiable_powerKernel hx
    have hs : ∀ a w, HasDerivAt (fun w => powerKernel x a (w + 1))
        (-powerKernel x (a + 1) (w + 1)) w := fun a w => by
      simpa [powerKernel] using (hd a (w + 1)).hasDerivAt.comp_add_const w 1
    have h1 : HasDerivAt (fun w => x * powerKernel x a w) (x * -powerKernel x (a + 1) w) w := by
      simpa [powerKernel] using (hd a w).hasDerivAt.const_mul x
    have h2 := ((hasDerivAt_id w).mul (hs a w)).sub ((hs (a - 1) w).const_mul (a : ℂ))
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun w => mul_powerKernel hx a w))
    rcases a with _ | a
    · simp only [Nat.cast_zero, zero_mul, sub_zero, id] at h3
      simp only [zero_add, Nat.cast_one, Nat.sub_self]
      linear_combination -h3
    · simp only [id, Nat.add_sub_cancel] at h3 ⊢
      push_cast at h3 ⊢
      linear_combination -h3

/-- A family of sequences that depends continuously on a point of a ball is bounded if, from some
place on, each term is at most the term before it or a constant. -/
theorem exists_bound_of_le_max {v : ℂ → ℕ → ℝ} {S : Set ℂ} {R C : ℝ} {m₀ : ℕ}
    (hv : ∀ m, Continuous fun z => v z m)
    (h : ∀ z ∈ S, ‖z‖ ≤ R → ∀ m ≥ m₀, v z (m + 1) ≤ max C (v z m)) :
    ∃ B, ∀ z ∈ S, ‖z‖ ≤ R → ∀ m, v z m ≤ B := by
  have hb : ∀ m, ∃ B, ∀ z, ‖z‖ ≤ R → v z m ≤ B := fun m => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image (hv m).continuousOn
    exact ⟨B, fun z hz => hB ⟨z, by simpa using hz, rfl⟩⟩
  choose B hB using hb
  have h1 : ∀ m ≤ m₀, |B m| ≤ ∑ m ∈ Finset.range (m₀ + 1), |B m| := fun m hm =>
    Finset.single_le_sum (f := fun m => |B m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  refine ⟨max C (∑ m ∈ Finset.range (m₀ + 1), |B m|), fun z hS hz m => ?_⟩
  have h2 : ∀ m ≤ m₀, v z m ≤ max C (∑ m ∈ Finset.range (m₀ + 1), |B m|) := fun m hm =>
    ((hB m z hz).trans ((le_abs_self _).trans (h1 m hm))).trans (le_max_right _ _)
  rcases le_total m m₀ with hm | hm
  · exact h2 m hm
  · induction m, hm using Nat.le_induction with
    | base => exact h2 m₀ le_rfl
    | succ m hm ih => exact (h z hS hz m hm).trans (max_le (le_max_left _ _) ih)

theorem exists_bound_of_le_add_half {v : ℂ → ℕ → ℝ} {R C : ℝ} {m₀ : ℕ}
    (hv : ∀ m, Continuous fun z => v z m)
    (h : ∀ z, ‖z‖ ≤ R → ∀ m ≥ m₀, v z (m + 1) ≤ C + v z m / 2) :
    ∃ B, ∀ z, ‖z‖ ≤ R → ∀ m, v z m ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_of_le_max (S := Set.univ) (C := 2 * C) hv
    fun z _ hz m hm => (h z hz m hm).trans (by
      rcases le_total (2 * C) (v z m) with h1 | h1
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith))
  exact ⟨B, fun z => hB z (Set.mem_univ z)⟩

theorem exists_powerKernel_le (hx : x ≠ 0) (R : ℝ) : ∀ a, ∃ C : ℝ, ∀ w : ℂ, ‖w‖ ≤ R →
    ∀ m : ℕ, ‖powerKernel x a (w + m)‖ ≤ C * (3 * ‖x‖) ^ m / m ! := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  suffices H : ∀ a, (∃ C, ∀ w, ‖w‖ ≤ R → ∀ m : ℕ,
      a * ‖powerKernel x (a - 1) (w + m)‖ * m ! / (3 * ‖x‖) ^ m ≤ C) →
      ∃ C, ∀ w, ‖w‖ ≤ R → ∀ m : ℕ, ‖powerKernel x a (w + m)‖ * m ! / (3 * ‖x‖) ^ m ≤ C by
    have H' : ∀ a, ∃ C, ∀ w, ‖w‖ ≤ R → ∀ m : ℕ,
        ‖powerKernel x a (w + m)‖ * m ! / (3 * ‖x‖) ^ m ≤ C := by
      intro a
      induction a with
      | zero => exact H 0 ⟨0, fun w _ m => by simp⟩
      | succ a ih =>
        obtain ⟨C, hC⟩ := ih
        refine H (a + 1) ⟨(a + 1 : ℕ) * C, fun w hw m => ?_⟩
        rw [Nat.add_sub_cancel, mul_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hC w hw m) (by positivity)
    intro a
    obtain ⟨C, hC⟩ := H' a
    refine ⟨C, fun w hw m => ?_⟩
    rw [le_div_iff₀ (by positivity), ← div_le_iff₀ (by positivity)]
    exact hC w hw m
  rintro a ⟨C, hC⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (3 * R + 2)
  refine exists_bound_of_le_add_half (m₀ := m₀) (C := C) (fun m => ?_) fun w hw m hm => ?_
  · exact ((((differentiable_powerKernel hx a).continuous.comp
      (continuous_id.add continuous_const)).norm).mul continuous_const).div_const _
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  have hm' : 3 * R + 2 ≤ m := hm₀.trans (by exact_mod_cast hm)
  have hn : (m : ℝ) - R ≤ ‖w + m‖ := by
    have := norm_sub_norm_le (m : ℂ) (-w)
    rw [norm_neg, sub_neg_eq_add, add_comm (m : ℂ), Complex.norm_natCast] at this
    linarith
  have h1 : ‖w + m‖ * ‖powerKernel x a (w + (m + 1 : ℕ))‖ ≤
      ‖x‖ * ‖powerKernel x a (w + m)‖ + a * ‖powerKernel x (a - 1) (w + (m + 1 : ℕ))‖ := by
    have := mul_powerKernel hx a (w + m)
    rw [eq_sub_iff_add_eq] at this
    push_cast
    rw [← add_assoc, ← norm_mul, ← this]
    refine (norm_add_le _ _).trans (by simp)
  have h2 := hC w hw (m + 1)
  set p := ‖powerKernel x a (w + (m + 1 : ℕ))‖
  set q := ‖powerKernel x a (w + m)‖
  set s := ‖powerKernel x (a - 1) (w + (m + 1 : ℕ))‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  set D : ℝ := (3 * ‖x‖) ^ m
  have hD : 0 < D := by positivity
  have hf : (0 : ℝ) < m ! := by positivity
  rw [pow_succ, Nat.factorial_succ] at h2 ⊢
  push_cast at h2 ⊢
  have h3 : p * ((m : ℝ) - R) ≤ ‖x‖ * q + a * s := by nlinarith
  have h4 : (1 : ℝ) ≤ m - R := by linarith
  have h5 : a * s * ((m + 1) * m !) / (D * (3 * ‖x‖)) ≤ C := h2
  have h6 : p ≤ (‖x‖ * q) / (m - R) + a * s := by
    rw [div_add' _ _ _ (by linarith), le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (norm_nonneg
      (powerKernel x (a - 1) (w + (m + 1 : ℕ))))]
  have h7 : (m + 1 : ℝ) / (3 * (m - R)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  calc p * ((m + 1) * m !) / (D * (3 * ‖x‖))
      ≤ ((‖x‖ * q) / (m - R) + a * s) * ((m + 1) * m !) / (D * (3 * ‖x‖)) := by gcongr
    _ = a * s * ((m + 1) * m !) / (D * (3 * ‖x‖)) + (m + 1) / (3 * (m - R)) * (q * m ! / D) := by
      field_simp
      ring
    _ ≤ C + 1 / 2 * (q * m ! / D) := by gcongr
    _ = _ := by ring

theorem mul_cpow_of_im_nonneg {t : ℂ} (hx : 0 < x.im) (ht : ‖t‖ < 1) (h : 0 ≤ (x * (1 + t)).im)
    (w : ℂ) : (x * (1 + t)) ^ w = x ^ w * (1 + t) ^ w := by
  refine Complex.mul_cpow ?_ w
  have h1 : 0 < (1 + t).re := by
    have := (abs_le.1 (Complex.abs_re_le_norm t)).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have h3 := Complex.arg_nonneg_iff.2 hx.le
  have h4 := Complex.arg_le_pi x
  refine ⟨by linarith [Real.pi_pos], not_lt.1 fun h5 => ?_⟩
  have h6 : (x * (1 + t)).im = ‖x‖ * ‖1 + t‖ * Real.sin (x.arg + (1 + t).arg) := by
    rw [Real.sin_add, Complex.mul_im, ← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x,
      ← Complex.norm_mul_cos_arg (1 + t), ← Complex.norm_mul_sin_arg (1 + t)]
    ring
  have h7 : Real.sin (x.arg + (1 + t).arg) < 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) (by linarith)
  have h8 : 0 < ‖x‖ * ‖1 + t‖ := mul_pos (norm_pos_iff.2 fun h => by simp [h] at hx)
    (norm_pos_iff.2 fun h => by simp [h] at h1)
  exact absurd h (not_le.2 (h6 ▸ mul_neg_of_pos_of_neg h8 h7))

/-- The Taylor series of `x^{w-1} / Γ(w)` in `x`. -/
theorem hasSum_powerKernel {d : ℂ} (hx : 0 < x.im) (hd : ‖d‖ < ‖x‖) (h : 0 ≤ (x + d).im) (w : ℂ) :
    HasSum (fun m : ℕ => d ^ m / m ! * powerKernel x 0 (w - m)) (powerKernel (x + d) 0 w) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have ht : ‖d / x‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.2 hx0)).2 hd
  have h1 : x + d = x * (1 + d / x) := by field_simp
  have h2 : ∀ m : ℕ, powerKernel x 0 (w - m) * x ^ m =
      (descPochhammer ℤ m).smeval (w - 1) * powerKernel x 0 w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := mul_powerKernel hx0 0 (w - (m + 1 : ℕ))
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, pow_succ]
      simp only [Polynomial.smeval_sub, Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast,
        pow_zero, nsmul_eq_mul, mul_one]
      push_cast at this ⊢
      rw [show w - (m + 1) + 1 = w - m by ring] at this
      linear_combination x ^ m * this + (w - (m + 1)) * ih
  have h3 := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := w - 1)).hasSum
    (y := d / x) (by rwa [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff])
  simp only [zero_add] at h3
  have h4 := h3.mul_left (powerKernel x 0 w)
  have h5 : powerKernel (x + d) 0 w = powerKernel x 0 w * (1 + d / x) ^ (w - 1) := by
    simp only [powerKernel]
    rw [h1, mul_cpow_of_im_nonneg hx ht (h1 ▸ h)]
    ring
  rw [h5]
  refine h4.congr_fun fun m => ?_
  have h6 : (m ! : ℂ) * Ring.choose (w - 1) m = (descPochhammer ℤ m).smeval (w - 1) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have h7 : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [binomialSeries_apply]
  simp only [List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have h8 := h2 m
  rw [← h6] at h8
  have h9 : x ^ m ≠ 0 := pow_ne_zero m hx0
  rw [div_pow]
  field_simp
  linear_combination d ^ m * h8

end MolecularGround
