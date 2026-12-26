module

public import MolecularGround.Analysis.ContinuumContourAbsorb

/-! Exact radial test derivative error for the basic estimate. The test
(e^{i(θ-β)}m² \bar v) with (V=mv) produces this expression. -/

open Complex

@[expose] public noncomputable section

namespace MolecularGround

/-- Weighted derivative multiplication, after factoring the known unit phase
and cancelling one m and m⁻¹. -/
def continuumWeightedRadialProduct (μp θp βp : ℝ) (V D : ℂ) : ℂ :=
  (star D + ((μp:ℂ)+Complex.I*((θp-βp):ℝ))*star V) * (D-(μp:ℂ)*V)

theorem continuumWeightedRadialProduct_error (μp θp βp : ℝ) (V D : ℂ) :
    ‖continuumWeightedRadialProduct μp θp βp V D - star D*D‖ ≤
      (2*|μp|+|θp|+|βp|)*‖V‖*‖D‖ +
        (μp^2+(|θp|+|βp|)*|μp|)*‖V‖^2 := by
  let a : ℂ := (μp:ℂ)+Complex.I*((θp-βp):ℝ)
  have ha : ‖a‖ ≤ |μp| + |θp| + |βp| := by
    calc
      _ ≤ ‖(μp:ℂ)‖+‖Complex.I*((θp-βp):ℝ)‖ := norm_add_le _ _
      _ = |μp|+|θp-βp| := by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      _ ≤ _ := by have h := abs_sub_le θp 0 βp; simp only [sub_zero, zero_sub, abs_neg] at h; linarith
  have he : continuumWeightedRadialProduct μp θp βp V D - star D*D =
      a*star V*D - (μp:ℂ)*star D*V - (μp:ℂ)*a*star V*V := by
    unfold continuumWeightedRadialProduct a
    ring
  rw [he]
  have h1 := norm_sub_le (a*star V*D - (μp:ℂ)*star D*V) ((μp:ℂ)*a*star V*V)
  have h2 := norm_sub_le (a*star V*D) ((μp:ℂ)*star D*V)
  simp only [norm_mul, norm_star,Complex.norm_real,Real.norm_eq_abs] at h1 h2
  have ha1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (norm_nonneg V)) (norm_nonneg D)
  have ha2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (abs_nonneg μp)) (norm_nonneg V)) (norm_nonneg V)
  have hμ : |μp| * |μp| = μp^2 := by rw [← pow_two, sq_abs]
  nlinarith

/-- For the admissible contour the factor (1+iτ)⁻¹ has norm at most one;
the weight error therefore has the same control after the radial coefficient. -/
theorem continuumWeightedRadialCoefficient_error (μp θp βp τ β : ℝ) (V D : ℂ) :
    ‖(Complex.exp ((↑(-β):ℂ)*Complex.I) / (2*(1+Complex.I*(τ:ℂ)))) *
      (continuumWeightedRadialProduct μp θp βp V D - star D*D)‖ ≤
      ((2*|μp|+|θp|+|βp|)*‖V‖*‖D‖ +
        (μp^2+(|θp|+|βp|)*|μp|)*‖V‖^2)/2 := by
  have hsl : 1 ≤ ‖1+Complex.I*(τ:ℂ)‖ := by
    have h := Complex.abs_re_le_norm (1+Complex.I*(τ:ℂ))
    simpa [Complex.add_re,Complex.mul_re] using h
  have hden : 2 ≤ ‖2*(1+Complex.I*(τ:ℂ))‖ := by simp only [norm_mul,norm_ofNat]; linarith
  have hrot : ‖Complex.exp ((↑(-β):ℂ)*Complex.I)‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re]
  have hcoef : ‖Complex.exp ((↑(-β):ℂ)*Complex.I) / (2*(1+Complex.I*(τ:ℂ)))‖ ≤ 1/2 := by
    rw [norm_div,hrot]
    exact one_div_le_one_div_of_le (by norm_num) hden
  rw [norm_mul]
  have herr := continuumWeightedRadialProduct_error μp θp βp V D
  calc
    _ ≤ 1/2 * ‖continuumWeightedRadialProduct μp θp βp V D - star D*D‖ :=
      mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left herr (show 0 ≤ (1:ℝ)/2 by norm_num)]


/-- In the exterior region β is constant; the derivative-of-weight and
derivative-of-angle errors are bounded by a small multiple of the two
radial norm densities. This is expressed with the available small
bounds ε,σ on |μ'|√r and |θ'|√r respectively. -/
theorem continuumWeightedRadialExterior_error {μp θp τ β r ε σ : ℝ} (V D : ℂ)
    (hr : 0 < r) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hμ : |μp| * Real.sqrt r ≤ ε)
    (hθ : |θp| * Real.sqrt r ≤ σ) :
    ‖(Complex.exp ((↑(-β):ℂ)*Complex.I) / (2*(1+Complex.I*(τ:ℂ)))) *
      (continuumWeightedRadialProduct μp θp 0 V D - star D*D)‖ ≤
      ((2*ε+σ)/4 + (ε^2+σ*ε)/2)*(‖D‖^2 + ‖V‖^2/r) := by
  have h := continuumWeightedRadialCoefficient_error μp θp 0 τ β V D
  simp only [abs_zero,add_zero] at h
  let s := Real.sqrt r
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hs2 : s^2 = r := Real.sq_sqrt hr.le
  have h1 : |μp| ≤ ε/s := (le_div_iff₀ hs).2 hμ
  have h2 : |θp| ≤ σ/s := (le_div_iff₀ hs).2 hθ
  have hμ2 : μp^2 ≤ (ε/s)^2 := by
    rw [← sq_abs μp]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hθμ : |θp| * |μp| ≤ (σ/s)*(ε/s) :=
    mul_le_mul h2 h1 (abs_nonneg _) (div_nonneg hσ hs.le)
  have h3 : (2*|μp|+|θp|)*‖V‖*‖D‖ ≤ (2*(ε/s)+σ/s)*‖V‖*‖D‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _)
  have h4 : (μp^2+|θp| * |μp|)*‖V‖^2 ≤ ((ε/s)^2+(σ/s)*(ε/s))*‖V‖^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have he1 : (2*(ε/s)+σ/s)*‖V‖*‖D‖ = (2*ε+σ)*(‖V‖/s)*‖D‖ := by field_simp <;> ring
  have he2 : ((ε/s)^2+(σ/s)*(ε/s))*‖V‖^2 = (ε^2+σ*ε)*(‖V‖/s)^2 := by field_simp <;> ring
  have he3 : (‖V‖/s)^2 = ‖V‖^2/r := by rw [div_pow,hs2]
  have hY : 2*(‖V‖/s)*‖D‖ ≤ ‖D‖^2 + (‖V‖/s)^2 := by
    nlinarith [sq_nonneg (‖D‖-‖V‖/s)]
  have hY1 := mul_le_mul_of_nonneg_left hY (show 0 ≤ 2*ε+σ by positivity)
  have hY2 := mul_nonneg (show 0 ≤ ε^2+σ*ε by positivity) (sq_nonneg ‖D‖)
  rw [he1] at h3
  rw [he2] at h4
  rw [← he3]
  nlinarith

end MolecularGround
