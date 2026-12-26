module

public import MolecularGround.Analysis.Products
public import MolecularGround.Analysis.SlopeRadius
public import MolecularGround.Analysis.SmallCubes

/-!
# Weights that are functions of the radius on the curve

The logarithmic derivatives of the weights `e^{l M} (a + M)^k`, with `M = slopeRadius σ`, are at
most a constant that does not depend on the bound of the slope (`IsSlope.abs_curveRate_le`). For
one slope the weights grow slower than every exponential function of `|x|`
(`IsSlope.exists_curveWeight_le`), so no cutoff is needed for a function that decays exponentially.
-/

open MeasureTheory Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {C Y : ℝ} {σ : ℝ → ℝ}

namespace IsSlope

lemma hasDerivAt_area (h : IsSlope C Y σ) (s : ℝ) :
    HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, σ r) (σ s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.smooth.continuous.intervalIntegrable _ _)
    (h.smooth.continuous.stronglyMeasurableAtFilter _ _) h.smooth.continuous.continuousAt

lemma contDiff_area (h : IsSlope C Y σ) : ContDiff ℝ ∞ fun s => ∫ r in (0 : ℝ)..s, σ r := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (h.hasDerivAt_area s).differentiableAt, ?_⟩
  rw [show deriv (fun s => ∫ r in (0 : ℝ)..s, σ r) = σ from funext fun s =>
    (h.hasDerivAt_area s).deriv]
  exact h.smooth

/-- The square of the slope is at most a multiple of its integral. -/
lemma sq_le_area (h : IsSlope C Y σ) (hY : 0 ≤ Y) (s : ℝ) :
    σ s ^ 2 ≤ 2 * C * ∫ r in (0 : ℝ)..s, σ r := by
  have h0 : σ 0 = 0 := h.zero 0 (by simpa using hY)
  have hσ : ∀ s, HasDerivAt σ (deriv σ s) s := fun s =>
    (h.smooth.differentiable (by simp) s).hasDerivAt
  have hmono : Monotone σ := monotone_of_deriv_nonneg (h.smooth.differentiable (by simp))
    h.deriv_nonneg
  let f : ℝ → ℝ := fun s => 2 * C * (∫ r in (0 : ℝ)..s, σ r) - σ s ^ 2
  have hf : ∀ s, HasDerivAt f (2 * σ s * (C - deriv σ s)) s := fun s => by
    refine (((h.hasDerivAt_area s).const_mul (2 * C)).sub ((hσ s).pow 2)).congr_deriv ?_
    push_cast
    ring
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  suffices h1 : 0 ≤ f s by
    simpa [f] using h1
  rw [← hf0]
  rcases le_total 0 s with hs | hs
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hfc.continuousOn
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
      self_mem_Ici hs hs
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hf s).deriv]
    exact mul_nonneg (mul_nonneg zero_le_two (h0 ▸ hmono hs.le)) (sub_nonneg.2 (h.deriv_le s))
  · refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hfc.continuousOn
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
      hs self_mem_Iic hs
    rw [interior_Iic, mem_Iio] at hs
    rw [(hf s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h0 ▸ hmono hs.le])
      (sub_nonneg.2 (h.deriv_le s))

lemma area_nonneg (h : IsSlope C Y σ) (hY : 0 ≤ Y) (s : ℝ) : 0 ≤ ∫ r in (0 : ℝ)..s, σ r := by
  have h0 : σ 0 = 0 := h.zero 0 (by simpa using hY)
  have hmono : Monotone σ := monotone_of_deriv_nonneg (h.smooth.differentiable (by simp))
    h.deriv_nonneg
  rcases le_total 0 s with hs | hs
  · exact intervalIntegral.integral_nonneg hs fun r hr => h0 ▸ hmono hr.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs fun r hr => neg_nonneg.2 (h0 ▸ hmono hr.2)

lemma sum_area_nonneg (h : IsSlope C Y σ) (hY : 0 ≤ Y) (x : Config n) :
    0 ≤ ∑ p, ∫ r in (0 : ℝ)..x p, σ r :=
  Finset.sum_nonneg fun p _ => h.area_nonneg hY (x p)

lemma sq_slopeRadius (h : IsSlope C Y σ) (hY : 0 ≤ Y) (x : Config n) :
    slopeRadius σ x ^ 2 = 1 + 2 * ∑ p, ∫ r in (0 : ℝ)..x p, σ r :=
  Real.sq_sqrt (by linarith [h.sum_area_nonneg hY x])

lemma one_le_slopeRadius (h : IsSlope C Y σ) (hY : 0 ≤ Y) (x : Config n) : 1 ≤ slopeRadius σ x :=
  Real.one_le_sqrt.2 (by linarith [h.sum_area_nonneg hY x])

lemma contDiff_slopeRadius (h : IsSlope C Y σ) (hY : 0 ≤ Y) :
    ContDiff ℝ ∞ (slopeRadius σ : Config n → ℝ) := by
  have h1 : ContDiff ℝ ∞ fun x : Config n => 1 + 2 * ∑ p, ∫ r in (0 : ℝ)..x p, σ r :=
    contDiff_const.add (contDiff_const.mul (ContDiff.sum fun p _ =>
      h.contDiff_area.comp (EuclideanSpace.proj p : Config n →L[ℝ] ℝ).contDiff))
  exact h1.sqrt fun x => (by linarith [h.sum_area_nonneg hY x] : (0 : ℝ) < _).ne'

lemma partialDeriv_slopeRadius (h : IsSlope C Y σ) (hY : 0 ≤ Y) (p : Fin n × Fin 3)
    (x : Config n) : partialDeriv p (slopeRadius σ) x = σ (x p) / slopeRadius σ x := by
  have hM := (h.contDiff_slopeRadius (n := n) hY).differentiable (by simp) x
  have h1 := partialDeriv_mul hM hM p
  have h2 : (fun x : Config n => slopeRadius σ x * slopeRadius σ x) =
      fun x => 1 + 2 * ∑ q, ∫ r in (0 : ℝ)..x q, σ r := funext fun x => by
    rw [← sq, h.sq_slopeRadius hY]
  have h3 : ∀ q, DifferentiableAt ℝ (fun x : Config n => ∫ r in (0 : ℝ)..x q, σ r) x := fun q =>
    (h.contDiff_area.comp (EuclideanSpace.proj q : Config n →L[ℝ] ℝ).contDiff).differentiable
      (by simp) x
  have h4 : partialDeriv p (fun x : Config n => 1 + 2 * ∑ q, ∫ r in (0 : ℝ)..x q, σ r) x =
      2 * σ (x p) := by
    have h5 : partialDeriv p (fun x : Config n => ∑ q, ∫ r in (0 : ℝ)..x q, σ r) x = σ (x p) := by
      rw [partialDeriv_sum fun q _ => h3 q]
      simp_rw [partialDeriv_coordinate h.contDiff_area]
      simp [(h.hasDerivAt_area _).deriv]
    have h6 : DifferentiableAt ℝ (fun x : Config n => ∑ q, ∫ r in (0 : ℝ)..x q, σ r) x :=
      DifferentiableAt.fun_sum fun q _ => h3 q
    rw [partialDeriv, fderiv_const_add, fderiv_const_mul h6]
    simpa [partialDeriv] using h5
  rw [h2, h4] at h1
  have h7 := h.one_le_slopeRadius hY x
  rw [eq_div_iff (by linarith)]
  linarith

/-- The slope is at most `C` times the radius. -/
lemma abs_le_slopeRadius (h : IsSlope C Y σ) (hC : 1 ≤ C) (hY : 0 ≤ Y) (x : Config n)
    (p : Fin n × Fin 3) : |σ (x p)| ≤ C * slopeRadius σ x := by
  have h1 := h.one_le_slopeRadius hY x
  have h2 : ∫ r in (0 : ℝ)..x p, σ r ≤ ∑ q, ∫ r in (0 : ℝ)..x q, σ r :=
    Finset.single_le_sum (f := fun q => ∫ r in (0 : ℝ)..x q, σ r)
      (fun q _ => h.area_nonneg hY (x q)) (Finset.mem_univ p)
  have h3 := h.sq_slopeRadius hY x
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc σ (x p) ^ 2 ≤ 2 * C * ∫ r in (0 : ℝ)..x p, σ r := h.sq_le_area hY _
    _ ≤ C * slopeRadius σ x ^ 2 := by nlinarith
    _ ≤ (C * slopeRadius σ x) ^ 2 := by nlinarith [sq_nonneg (slopeRadius σ x)]

/-- The radius on one curve grows slower than `|x|`. -/
lemma exists_slopeRadius_le (h : IsSlope C Y σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ x : Config n, slopeRadius σ x ≤ ε * ‖x‖ + K := by
  obtain ⟨N, hN⟩ := h.bounded
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  set A : ℝ := Fintype.card (Fin n × Fin 3) * N with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 + A / ε, fun x => Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  have h1 : ∑ p, ∫ r in (0 : ℝ)..x p, σ r ≤ A * ‖x‖ := by
    refine (Finset.sum_le_card_nsmul _ _ (N * ‖x‖) fun p _ => ?_).trans_eq (by
      rw [Finset.card_univ, nsmul_eq_mul, hA]; ring)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x p) (f := σ)
      fun r _ => (Real.norm_eq_abs _).trans_le (hN r)
    rw [sub_zero] at h2
    exact (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x p) hN0))
  have h2 : ε * (A / ε) = A := by field_simp
  have h3 := norm_nonneg x
  have h4 : 0 ≤ A / ε := by positivity
  nlinarith [mul_nonneg hε.le h3, sq_nonneg (ε * ‖x‖), mul_nonneg h4 h4]

end IsSlope

/-! ## Weights -/

/-- The weight `e^{l M} (a + M)^k`, where `M` is the radius on the curve. -/
def curveWeight (σ : ℝ → ℝ) (l k a : ℝ) (x : Config n) : ℝ :=
  Real.exp (l * slopeRadius σ x + k * Real.log (a + slopeRadius σ x))

/-- The logarithmic derivative of the weight in the coordinate `p`. -/
def curveRate (σ : ℝ → ℝ) (l k a : ℝ) (p : Fin n × Fin 3) (x : Config n) : ℝ :=
  (l + k / (a + slopeRadius σ x)) * (σ (x p) / slopeRadius σ x)

variable {l k a : ℝ}

lemma curveWeight_pos (x : Config n) : 0 < curveWeight σ l k a x := Real.exp_pos _

lemma sq_curveWeight (x : Config n) :
    curveWeight σ l k a x ^ 2 = curveWeight σ (2 * l) (2 * k) a x := by
  rw [curveWeight, curveWeight, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma curveWeight_zero (x : Config n) :
    curveWeight σ l 0 a x = Real.exp (l * slopeRadius σ x) := by
  rw [curveWeight, zero_mul, add_zero]

namespace IsSlope

lemma curveWeight_one (h : IsSlope C Y σ) (hY : 0 ≤ Y) (ha : 0 ≤ a) (x : Config n) :
    curveWeight σ l 1 a x = Real.exp (l * slopeRadius σ x) * (a + slopeRadius σ x) := by
  have h1 := h.one_le_slopeRadius hY x
  rw [curveWeight, one_mul, Real.exp_add, Real.exp_log (by linarith)]

lemma contDiff_curveWeight (h : IsSlope C Y σ) (hY : 0 ≤ Y) (ha : 0 ≤ a) :
    ContDiff ℝ ∞ (curveWeight σ l k a : Config n → ℝ) := by
  have h1 := h.contDiff_slopeRadius (n := n) hY
  exact ((contDiff_const.mul h1).add (contDiff_const.mul ((contDiff_const.add h1).log fun x =>
    (by linarith [h.one_le_slopeRadius hY x] : 0 < a + slopeRadius σ x).ne'))).exp

lemma partialDeriv_curveWeight (h : IsSlope C Y σ) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    (p : Fin n × Fin 3) (x : Config n) : partialDeriv p (curveWeight σ l k a) x =
      curveWeight σ l k a x * curveRate σ l k a p x := by
  have h1 := ((h.contDiff_slopeRadius (n := n) hY).differentiable (by simp) x).hasFDerivAt
  have h2 : a + slopeRadius σ x ≠ 0 := by linarith [h.one_le_slopeRadius hY x]
  have h3 := ((h1.const_mul l).add (((h1.const_add a).log h2).const_mul k)).exp
  have h4 : fderiv ℝ (curveWeight σ l k a) x = _ := h3.fderiv
  rw [partialDeriv, h4, curveRate, ← h.partialDeriv_slopeRadius hY]
  simp only [smul_apply, add_apply, Pi.add_apply, smul_eq_mul, partialDeriv, curveWeight]
  field_simp

/-- The logarithmic derivatives of the weights are bounded. -/
lemma abs_curveRate_le (h : IsSlope C Y σ) (hC : 1 ≤ C) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (p : Fin n × Fin 3) (x : Config n) :
    |curveRate σ l k a p x| ≤ (l + k) * C := by
  have h1 := h.one_le_slopeRadius hY x
  have h2 : k / (a + slopeRadius σ x) ≤ k := div_le_self hk (by linarith)
  have h3 : 0 ≤ k / (a + slopeRadius σ x) := div_nonneg hk (by linarith)
  rw [curveRate, abs_mul, abs_of_nonneg (by linarith : 0 ≤ l + k / (a + slopeRadius σ x)),
    abs_div, abs_of_pos (by linarith : 0 < slopeRadius σ x)]
  exact mul_le_mul (by linarith) ((div_le_iff₀ (by linarith)).2 (h.abs_le_slopeRadius hC hY x p))
    (by positivity) (by linarith)

/-- The weights grow slower than every exponential function. -/
lemma exists_curveWeight_le (h : IsSlope C Y σ) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hk : k ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ K ≥ 0, ∀ x : Config n, curveWeight σ l k a x ≤ K * Real.exp (r * ‖x‖) := by
  obtain ⟨K, hK⟩ := h.exists_slopeRadius_le (n := n) (div_pos hr (by linarith : 0 < l + 1))
  refine ⟨Real.exp ((l + 1) * K + a), (Real.exp_pos _).le, fun x => ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := h.one_le_slopeRadius hY x
  have h2 : 0 ≤ Real.log (a + slopeRadius σ x) := Real.log_nonneg (by linarith)
  have h3 : Real.log (a + slopeRadius σ x) ≤ a + slopeRadius σ x := Real.log_le_self (by linarith)
  have h4 := mul_le_mul_of_nonneg_left (hK x) (by linarith : 0 ≤ l + 1)
  have h5 : (l + 1) * (r / (l + 1) * ‖x‖ + K) = r * ‖x‖ + (l + 1) * K := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right hk h2]

end IsSlope

end MolecularGround
