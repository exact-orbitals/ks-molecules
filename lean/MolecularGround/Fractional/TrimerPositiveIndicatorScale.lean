module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A smooth logarithmic approximation to the positive-set indicator. -/

open Filter Topology Real
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

def indicatorEpsilon (n : ℕ) : ℝ := exp (-((n:ℝ)+1))

def positiveIndicatorScale (n : ℕ) (t : ℝ) : ℝ := arsinh (t/indicatorEpsilon n)/((n:ℝ)+1)

theorem indicatorEpsilon_pos (n : ℕ) : 0 < indicatorEpsilon n := exp_pos _

theorem indicatorEpsilon_le_one (n : ℕ) : indicatorEpsilon n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem indicatorEpsilon_tendsto : Tendsto indicatorEpsilon atTop (𝓝 0) :=
  by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hN)

theorem positiveIndicatorScale_smooth (n : ℕ) : ContDiff ℝ ∞ (positiveIndicatorScale n) :=
  ((Real.contDiff_arsinh).comp (contDiff_id.div_const _)).div_const _

private theorem scaledSqrt {t ε : ℝ} (hε : 0 < ε) :
    ε*√(1 + (t/ε)^2) = √(ε^2+t^2) := by
  have h₁ : 0 ≤ 1 + (t/ε)^2 := by positivity
  have h₂ : 0 ≤ ε^2+t^2 := by positivity
  apply (sq_eq_sq₀ (mul_nonneg hε.le (sqrt_nonneg _)) (sqrt_nonneg _)).mp
  rw [mul_pow, sq_sqrt h₁, sq_sqrt h₂]
  field_simp

private theorem positiveIndicatorScale_log (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    positiveIndicatorScale n t =
      1 + log (t + √(indicatorEpsilon n^2+t^2))/((n:ℝ)+1) := by
  let e := indicatorEpsilon n
  let N := (n:ℝ)+1
  have he : 0 < e := indicatorEpsilon_pos n
  have hN : 0 < N := by positivity
  have hs : √(1+(t/e)^2) = √(e^2+t^2)/e := by
    rw [eq_div_iff he.ne',mul_comm]
    exact scaledSqrt he
  have hpos : 0 < t + √(e^2+t^2) := add_pos_of_nonneg_of_pos ht (sqrt_pos.mpr (by positivity))
  change arsinh (t/e)/N = _
  rw [arsinh,hs,← add_div, Real.log_div hpos.ne' he.ne']
  have hl : log e = -N := log_exp _
  change _ = 1 + log (t + √(e^2+t^2))/N
  rw [hl]
  field_simp
  ring

theorem positiveIndicatorScale_tendsto (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => positiveIndicatorScale n t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  rcases ht.eq_or_lt with h | h
  · simp [← h,positiveIndicatorScale]
  have h₁ := ((indicatorEpsilon_tendsto.pow 2).add_const (t^2)).sqrt.const_add t
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq ht] at h₁
  have h₂ := h₁.log (add_pos h h).ne'
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h₃ := (h₂.div_atTop hN).const_add 1
  simp only [add_zero] at h₃
  rw [ite_eq_left h]
  exact h₃.congr fun n => (positiveIndicatorScale_log n ht).symm

theorem positiveIndicatorScale_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ positiveIndicatorScale n t ∧ positiveIndicatorScale n t ≤ 1+2*t := by
  let e := indicatorEpsilon n
  let N := (n:ℝ)+1
  have he : 0 < e := indicatorEpsilon_pos n
  have hN : 1 ≤ N := by dsimp [N]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have e1 : e ≤ 1 := indicatorEpsilon_le_one n
  constructor
  · exact div_nonneg (arsinh_nonneg_iff.mpr (div_nonneg ht he.le)) hN₀.le
  · rw [positiveIndicatorScale_log n ht]
    change 1 + log (t+√(e^2+t^2))/N ≤ _
    have hs : √(e^2+t^2) ≤ e+t := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hp : 0 < t+√(e^2+t^2) := by positivity
    have h := Real.log_le_sub_one_of_pos hp
    apply add_le_add_right
    exact (div_le_iff₀ hN₀).mpr (by nlinarith only [h,hs,e1,mul_nonneg ht (sub_nonneg.mpr hN)])

theorem positiveIndicatorScale_deriv (n : ℕ) (t : ℝ) :
    deriv (positiveIndicatorScale n) t =
      (√(t^2+indicatorEpsilon n^2) * ((n:ℝ)+1))⁻¹ := by
  let e := indicatorEpsilon n
  have he := indicatorEpsilon_pos n
  have h := ((Real.hasDerivAt_arsinh (t/e)).comp t
    ((hasDerivAt_id t).div_const e)).div_const ((n:ℝ)+1)
  have hderiv : deriv (positiveIndicatorScale n) t = _ := h.deriv
  change _ = (√(t^2+e^2)*((n:ℝ)+1))⁻¹
  rw [hderiv, show √(t^2+e^2) = e*√(1+(t/e)^2) by rw [scaledSqrt he,add_comm]]
  simp only [div_eq_mul_inv,one_mul,mul_inv_rev]
  ring

theorem positiveIndicatorScale_deriv_bounded (n : ℕ) (t : ℝ) :
    |deriv (positiveIndicatorScale n) t| ≤ (indicatorEpsilon n * ((n:ℝ)+1))⁻¹ := by
  rw [positiveIndicatorScale_deriv,abs_of_nonneg (by positivity)]
  have h : indicatorEpsilon n ≤ √(t^2+indicatorEpsilon n^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg t])
  exact inv_anti₀ (by
    exact mul_pos (indicatorEpsilon_pos n) (by positivity))
      (mul_le_mul_of_nonneg_right h (by positivity))

theorem positiveIndicatorScale_deriv_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |deriv (positiveIndicatorScale n) t| ≤
      (2/((n:ℝ)+1)) / (t+indicatorEpsilon n) := by
  let e := indicatorEpsilon n
  let N := (n:ℝ)+1
  have he : 0 < e := indicatorEpsilon_pos n
  have hN : 0 < N := by positivity
  have hS : 0 < √(t^2+e^2) := sqrt_pos.mpr (by positivity)
  rw [positiveIndicatorScale_deriv,abs_of_nonneg (by positivity)]
  change (√(t^2+e^2)*N)⁻¹ ≤ (2/N)/(t+e)
  have h₁ : t ≤ √(t^2+e^2) := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg e])
  have h₂ : e ≤ √(t^2+e^2) := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg t])
  rw [div_div, ← one_div]
  apply (div_le_div_iff₀ (mul_pos hS hN) (mul_pos hN (add_pos_of_nonneg_of_pos ht he))).mpr
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hN.le]

end MolecularGround.Fractional.ReciprocalCrossing
