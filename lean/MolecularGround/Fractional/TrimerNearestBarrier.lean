module

public import MolecularGround.Fractional.TrimerTaggedRate

/-! Uniform moments about the nearest site in the shifted Coulomb weights. -/

open Filter
open scoped BigOperators

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

def radialSiteWeight (κ p r : ℝ) : ℝ := Real.exp (-κ*r) * r^p

theorem radialSiteWeight_pos {κ p r : ℝ} (hr : 0 < r) :
    0 < radialSiteWeight κ p r := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)

theorem siteWeight_moment {κ p d r : ℝ}
    (hκ : 1/2 ≤ κ) (hp : p ≤ 1) (hd : 1 ≤ d) (hr : d ≤ r) :
    (1+r-d)^2 * radialSiteWeight κ p r ≤
      (48*Real.exp (1/2)) * radialSiteWeight κ p d := by
  let e := r-d
  have he : 0 ≤ e := sub_nonneg.mpr hr
  have hd0 : 0 < d := by linarith
  have hr0 : 0 < r := hd0.trans_le hr
  have hx : 1 ≤ r/d := (one_le_div hd0).2 hr
  have hpow : r^p ≤ (1+e)*d^p := by
    have h := Real.rpow_le_rpow_of_exponent_le hx hp
    rw [Real.div_rpow hr0.le hd0.le, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hd0 _)] at h
    refine h.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd0).2 ?_) (Real.rpow_nonneg hd0.le _))
    dsimp [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hd)]
  have hExp : Real.exp (-κ*r) ≤ Real.exp (-e/2) * Real.exp (-κ*d) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    dsimp [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hκ)]
  have hpol : (1+e)^3 ≤ 48 * Real.exp ((1+e)/2) := by
    have h := Real.pow_div_factorial_le_exp ((1+e)/2) (show 0 ≤ (1+e)/2 by positivity) 3
    norm_num at h
    nlinarith
  have hmoment : (1+e)^3 * Real.exp (-e/2) ≤ 48*Real.exp (1/2) := by
    have h := mul_le_mul_of_nonneg_right hpol (Real.exp_pos (-e/2)).le
    rw [mul_assoc, ← Real.exp_add, show (1+e)/2 + -e/2 = 1/2 by ring] at h
    exact h
  calc
    _ = (1+e)^2 * (Real.exp (-κ*r) * r^p) := by unfold radialSiteWeight e; ring
    _ ≤ (1+e)^2 * ((Real.exp (-e/2)*Real.exp (-κ*d))*((1+e)*d^p)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hExp hpow (Real.rpow_nonneg hr0.le _) (by positivity)) (sq_nonneg _)
    _ = ((1+e)^3 * Real.exp (-e/2)) * radialSiteWeight κ p d := by unfold radialSiteWeight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmoment (radialSiteWeight_pos hd0).le

/-- The correction carried by one site at distance r. -/
def nearestCorrection (a b r : ℝ) : ℝ := a - 1/r + b*r

/-- The divided radial operator on the corrected site weight. -/
def nearestResidual (κ p C d a b r : ℝ) : ℝ :=
  1/r^3 + (κ-(p+1)/r)*(1/r^2+b) +
  (1/r-1/d-C/d^2-p*(p+1)/(2*r^2))*nearestCorrection a b r

theorem nearestResidual_lower {κ p C d a b r : ℝ}
    (hκ : 1/2 ≤ κ) (hp₀ : -1 ≤ p) (hp : p ≤ 1)
    (hC : 0 ≤ C) (hd : 8 ≤ d) (hr : d ≤ r) (ha : 1/d ≤ a) (hb : 0 ≤ b) :
    (1/4)*(1/r^2+b) -
      ((C+1)*(a+b*(d+1))/d^2)*(1+r-d)^2 ≤ nearestResidual κ p C d a b r := by
  have hd0 : 0 < d := by linarith
  have hr0 : 0 < r := hd0.trans_le hr
  let e := r-d
  have he : 0 ≤ e := sub_nonneg.mpr hr
  have hDrift : (1/4:ℝ) ≤ κ-(p+1)/r := by
    have h : (p+1)/r ≤ 1/4 := (div_le_iff₀ hr0).2 (by linarith)
    linarith
  have hCoeff : -(e+C+1)/d^2 ≤ 1/r-1/d-C/d^2-p*(p+1)/(2*r^2) := by
    have h1 : -e/d^2 ≤ 1/r-1/d := by
      dsimp [e]
      field_simp [hd0.ne',hr0.ne']
      nlinarith [sq_nonneg (r-d)]
    have h2 : p*(p+1)/(2*r^2) ≤ 1/d^2 := by
      have h3 : p*(p+1) ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by linarith : 0 ≤ p+1)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg d),
        mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ r+d)]
    rw [show -(e+C+1)/d^2 = -e/d^2-C/d^2-1/d^2 by ring]
    linarith only [h1,h2]
  have ha0 : 0 ≤ a := (one_div_nonneg.mpr hd0.le).trans ha
  have hG0 : 0 ≤ nearestCorrection a b r := by
    unfold nearestCorrection
    linarith [one_div_le_one_div_of_le hd0 hr, mul_nonneg hb hr0.le]
  have hG : nearestCorrection a b r ≤ (a+b*(d+1))*(1+e) := by
    unfold nearestCorrection
    have heq : r = d+e := by dsimp [e]; ring
    have h1 : 0 ≤ a+b*d := by positivity
    nlinarith [mul_nonneg he h1, mul_nonneg hb (show 0 ≤ 1/r by positivity),
      one_div_nonneg.mpr hr0.le, congrArg (fun x => b*x) heq]
  have heC : e+C+1 ≤ (C+1)*(1+e) := by nlinarith [mul_nonneg he hC]
  have hCoeff' := mul_le_mul_of_nonneg_right hCoeff hG0
  have hBad : (e+C+1)/d^2 * nearestCorrection a b r ≤
      ((C+1)*(a+b*(d+1))/d^2)*(1+e)^2 := by
    calc
      _ ≤ (((C+1)*(1+e))/d^2)*((a+b*(d+1))*(1+e)) :=
        mul_le_mul (div_le_div_of_nonneg_right heC (sq_nonneg _)) hG hG0 (by positivity)
      _ = _ := by ring
  have hGain := mul_le_mul_of_nonneg_right hDrift (show 0 ≤ 1/r^2+b by positivity)
  dsimp only [e] at hBad hCoeff'
  rw [neg_div, neg_mul] at hCoeff'
  rw [show 1+(r-d) = 1+r-d by ring] at hBad
  unfold nearestResidual
  linarith only [hCoeff',hBad,hGain,show 0 ≤ (1:ℝ)/r^3 by positivity]

/-- Summing the site residuals retains a fixed positive multiple of the nearest weight. -/
theorem summedNearestResidual_lower {ι : Type*} [Fintype ι] {κ p C d a b : ℝ}
    {r : ι → ℝ} (k : ι) (hk : r k = d)
    (hκ : 1/2 ≤ κ) (hp₀ : -1 ≤ p) (hp : p ≤ 1) (hC : 0 ≤ C)
    (hd : 8 ≤ d) (hr : ∀ i, d ≤ r i) (ha : 1/d ≤ a) (hb : 0 ≤ b)
    (hsmall : (Fintype.card ι * (48*Real.exp (1/2))) * ((C+1)*(a+b*(d+1))) ≤
      (1+b*d^2)/8) :
    ((1/8)*(1/d^2+b))*radialSiteWeight κ p d ≤
      ∑ i, nearestResidual κ p C d a b (r i) * radialSiteWeight κ p (r i) := by
  have hd0 : 0 < d := by linarith
  have hs (i : ι) : 0 ≤ radialSiteWeight κ p (r i) :=
    (radialSiteWeight_pos (hd0.trans_le (hr i))).le
  have ha0 : 0 ≤ a := (one_div_nonneg.mpr hd0.le).trans ha
  let M := (C+1)*(a+b*(d+1))/d^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let U (i : ι) := ((1/4)*(1/(r i)^2+b))*radialSiteWeight κ p (r i)
  let V (i : ι) := (1+r i-d)^2 * radialSiteWeight κ p (r i)
  have hU : ((1/4)*(1/d^2+b))*radialSiteWeight κ p d ≤ ∑ i, U i := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := U)
      (fun i _ => mul_nonneg (by positivity) (hs i)) (Finset.mem_univ k)
    simpa [U,hk] using h
  have hV : ∑ i, V i ≤
      (Fintype.card ι * (48*Real.exp (1/2))) * radialSiteWeight κ p d := by
    calc
      _ ≤ ∑ _i : ι, (48*Real.exp (1/2))*radialSiteWeight κ p d :=
        Finset.sum_le_sum fun i _ => siteWeight_moment hκ hp (by linarith) (hr i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hCost : M * ∑ i, V i ≤ ((1/8)*(1/d^2+b))*radialSiteWeight κ p d := by
    refine (mul_le_mul_of_nonneg_left hV hM).trans ?_
    have ha : M * (Fintype.card ι * (48*Real.exp (1/2))) ≤ (1/8)*(1/d^2+b) := by
      dsimp [M]
      calc
        _ = (Fintype.card ι * (48*Real.exp (1/2))) * ((C+1)*(a+b*(d+1))) / d^2 := by ring
        _ ≤ ((1+b*d^2)/8)/d^2 := div_le_div_of_nonneg_right hsmall (sq_nonneg _)
        _ = _ := by field_simp [hd0.ne']
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (radialSiteWeight_pos hd0).le
  have hpSum : (∑ i, U i) - M * (∑ i, V i) ≤
      ∑ i, nearestResidual κ p C d a b (r i)*radialSiteWeight κ p (r i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [U,V,M]
    rw [← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right
      (nearestResidual_lower hκ hp₀ hp hC hd (hr i) ha hb) (hs i)
  linarith only [hU,hCost,hpSum]

end MolecularGround.Fractional.ReciprocalCrossing
