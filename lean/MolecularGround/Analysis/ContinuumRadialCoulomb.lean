module

public import Mathlib

/-! # The exterior Coulomb branch in the radial contour lemma

For unit direction `ω` and a fixed nucleus `R`, the analytic continuation of inverse
distance is (q^{-1}(1-2(ω·R)/q+|R|²/q²)^{-1/2}), with the branch anchored on the
positive real radius. We prove its holomorphicity and inverse-square remainder uniformly
outside (4|R|+1), as needed before the phase coercivity estimate.
-/

open Complex Set

@[expose] public noncomputable section

namespace MolecularGround

/-- The reciprocal square root on the right half-plane, composed with `1+u`. -/
def continuumReciprocalSqrt (u : ℂ) : ℂ :=
  Complex.exp (-(Complex.log (1 + u) * (1 / 2 : ℂ)))

private theorem continuum_one_add_re_pos {u : ℂ} (hu : ‖u‖ ≤ 3 / 4) :
    0 < (1 + u).re := by
  rw [Complex.add_re, Complex.one_re]
  have h := Complex.abs_re_le_norm u
  have h' := (abs_le.mp (h.trans hu)).1
  linarith

/-- The principal reciprocal square root has a linear remainder on the disk
`‖u‖≤3/4`. -/
theorem continuumReciprocalSqrt_bound {u : ℂ} (hu : ‖u‖ ≤ 3 / 4) :
    ‖continuumReciprocalSqrt u - 1‖ ≤ 2 * ‖u‖ := by
  have hzre := continuum_one_add_re_pos hu
  have hz : 1 + u ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    linarith
  let s := Complex.exp (Complex.log (1 + u) * (1 / 2 : ℂ))
  have hs : s ≠ 0 := Complex.exp_ne_zero _
  have hsq : s * s = 1 + u := by
    unfold s
    rw [← Complex.exp_add]
    have h : Complex.log (1 + u) * (1 / 2 : ℂ) +
        Complex.log (1 + u) * (1 / 2 : ℂ) = Complex.log (1 + u) := by ring
    rw [h, Complex.exp_log hz]
  have hnormsq : ‖s‖^2 = ‖1 + u‖ := by
    rw [pow_two, ← norm_mul, hsq]
  have hnormlo : 1 / 2 ≤ ‖s‖ := by
    have h : 1 ≤ ‖1 + u‖ + ‖u‖ := by
      calc
        _ = ‖(1 + u) - u‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    nlinarith [norm_nonneg s]
  have hsre : 0 ≤ s.re := by
    have harg : |(1 + u).arg| ≤ Real.pi / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.2 hzre.le
    have hIm : (Complex.log (1 + u) * (1/2 : ℂ)).im = (1 + u).arg / 2 := by
      simp [Complex.mul_im, Complex.log_im]
      ring
    have hcos : 0 ≤ Real.cos ((1 + u).arg / 2) := by
      apply Real.cos_nonneg_of_mem_Icc
      rw [abs_le] at harg
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    unfold s
    rw [Complex.exp_re, hIm]
    positivity
  have hs1 : 1 ≤ ‖s + 1‖ := by
    have h := Complex.re_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at h
    linarith
  have hident : (s⁻¹ - 1) * s * (s + 1) = -u := by
    calc
      _ = (1 - s) * (s + 1) := by field_simp [hs]
      _ = 1 - s*s := by ring
      _ = -u := by rw [hsq]; ring
  have hnid := congrArg (fun z : ℂ => ‖z‖) hident
  simp only [norm_mul, norm_neg] at hnid
  have hhalf : ‖s⁻¹ - 1‖ * (1/2) ≤ ‖u‖ := by
    calc
      _ ≤ ‖s⁻¹ - 1‖ * ‖s‖ :=
        mul_le_mul_of_nonneg_left hnormlo (norm_nonneg _)
      _ = ‖s⁻¹ - 1‖ * ‖s‖ * 1 := by ring
      _ ≤ _ := by
        rw [← hnid]
        exact mul_le_mul_of_nonneg_left hs1 (by positivity)
  rw [continuumReciprocalSqrt, Complex.exp_neg]
  change ‖s⁻¹ - 1‖ ≤ _
  linarith

/-- The dimensionless nuclear displacement on the complex radial ray. -/
def continuumRadialDisplacement (a b : ℝ) (q : ℂ) : ℂ :=
  -(2 : ℂ) * (a : ℂ) / q + (b : ℂ) / q^2

/-- Analytic inverse distance, excluding the nuclear charge. -/
def continuumRadialInverseDistance (a b : ℝ) (q : ℂ) : ℂ :=
  q⁻¹ * continuumReciprocalSqrt (continuumRadialDisplacement a b q)

theorem continuumRadialDisplacement_bound {r a b : ℝ} (hr : 0 ≤ r)
    (ha : |a| ≤ r) (hb : 0 ≤ b) (hb' : b ≤ r^2)
    {q : ℂ} (hq : 4 * r + 1 ≤ ‖q‖) :
    ‖continuumRadialDisplacement a b q‖ ≤ 3*r/‖q‖ ∧
      ‖continuumRadialDisplacement a b q‖ ≤ 3/4 := by
  have hqn : 0 < ‖q‖ := by linarith
  have hrq : r / ‖q‖ ≤ 1/4 := (div_le_iff₀ hqn).2 (by linarith)
  have hnon : 0 ≤ r / ‖q‖ := by positivity
  have hnorm : ‖continuumRadialDisplacement a b q‖ ≤ 2*r/‖q‖ + r^2/‖q‖^2 := by
    unfold continuumRadialDisplacement
    calc
      _ ≤ ‖-(2 : ℂ) * (a : ℂ) / q‖ + ‖(b : ℂ) / q^2‖ := norm_add_le _ _
      _ = 2*|a|/‖q‖ + b/‖q‖^2 := by
        simp [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, abs_of_nonneg hb]
      _ ≤ _ := by gcongr
  have hnorm' : ‖continuumRadialDisplacement a b q‖ ≤ 3 * (r / ‖q‖) := by
    calc
      _ ≤ 2*r/‖q‖ + r^2/‖q‖^2 := hnorm
      _ = 2*(r/‖q‖) + (r/‖q‖)^2 := by ring
      _ ≤ _ := by nlinarith
  constructor
  · convert hnorm' using 1 <;> ring
  · linarith

/-- The inverse-square far-field remainder in the continuum contour lemma. -/
theorem continuumRadialInverseDistance_remainder {r a b : ℝ} (hr : 0 ≤ r)
    (ha : |a| ≤ r) (hb : 0 ≤ b) (hb' : b ≤ r^2)
    {q : ℂ} (hq : 4*r+1 ≤ ‖q‖) :
    ‖continuumRadialInverseDistance a b q - q⁻¹‖ ≤ 6*r/‖q‖^2 := by
  have hd := continuumRadialDisplacement_bound hr ha hb hb' hq
  unfold continuumRadialInverseDistance
  rw [show q⁻¹ * continuumReciprocalSqrt (continuumRadialDisplacement a b q) - q⁻¹ =
    q⁻¹ * (continuumReciprocalSqrt (continuumRadialDisplacement a b q) - 1) by ring,
    norm_mul, norm_inv]
  calc
    _ ≤ ‖q‖⁻¹ * (2 * ‖continuumRadialDisplacement a b q‖) :=
      mul_le_mul_of_nonneg_left (continuumReciprocalSqrt_bound hd.2) (by positivity)
    _ ≤ ‖q‖⁻¹ * (2 * (3*r/‖q‖)) := by gcongr; exact hd.1
    _ = _ := by ring

/-- The branch is holomorphic at every exterior radius in the complex plane. -/
theorem continuumRadialInverseDistance_differentiableAt {r a b : ℝ} (hr : 0 ≤ r)
    (ha : |a| ≤ r) (hb : 0 ≤ b) (hb' : b ≤ r^2)
    {q : ℂ} (hq : 4*r+1 ≤ ‖q‖) :
    DifferentiableAt ℂ (continuumRadialInverseDistance a b) q := by
  have hqn : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    linarith
  have hre := continuum_one_add_re_pos
    (continuumRadialDisplacement_bound hr ha hb hb' hq).2
  have hslit : 1 + continuumRadialDisplacement a b q ∈ Complex.slitPlane := .inl hre
  unfold continuumRadialInverseDistance continuumReciprocalSqrt continuumRadialDisplacement
  fun_prop (disch := first | exact hqn | positivity | exact hslit)

/-- On the positive real axis the logarithmic branch coincides with the ordinary
reciprocal square root. -/
theorem continuumReciprocalSqrt_real {v : ℝ} (hv : 0 < 1+v) :
    continuumReciprocalSqrt (v : ℂ) = ((Real.sqrt (1+v))⁻¹ : ℝ) := by
  have hsqrt : Real.exp (Real.log (1+v) * (1/2 : ℝ)) = Real.sqrt (1+v) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv]
  unfold continuumReciprocalSqrt
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hv.le]
  calc
    _ = Complex.exp (↑(-(Real.log (1+v) * (1/2 : ℝ))) : ℂ) := by norm_cast
    _ = (↑(Real.exp (-(Real.log (1+v) * (1/2 : ℝ)))) : ℂ) := by rw [Complex.ofReal_exp]
    _ = _ := by rw [Real.exp_neg, hsqrt]

/-- The exterior radial branch matches the physical inverse distance at a real radius. -/
theorem continuumRadialInverseDistance_real {r a b q : ℝ} (hr : 0 ≤ r)
    (ha : |a| ≤ r) (hb : 0 ≤ b) (hb' : b ≤ r^2) (hq : 4*r+1 ≤ q) :
    continuumRadialInverseDistance a b (q : ℂ) =
      ((Real.sqrt (q^2 - 2*a*q + b))⁻¹ : ℝ) := by
  have hq0 : 0 < q := by linarith
  let v := -2*a/q+b/q^2
  have hv : 0 < 1+v := by
    have ha' : 2 * a / q ≤ 1/2 := (div_le_iff₀ hq0).2 (by linarith [le_abs_self a])
    dsimp [v]
    rw [show -2*a/q = -(2*a/q) by ring]
    linarith [div_nonneg hb (sq_nonneg q)]
  have hdisp : continuumRadialDisplacement a b (q : ℂ) = (v : ℂ) := by
    unfold continuumRadialDisplacement v
    push_cast
    ring
  unfold continuumRadialInverseDistance
  rw [hdisp, continuumReciprocalSqrt_real hv]
  have hfactor : q * Real.sqrt (1+v) = Real.sqrt (q^2 - 2*a*q + b) := by
    have harg : q^2 * (1+v) = q^2 - 2*a*q + b := by
      dsimp [v]
      field_simp [hq0.ne']
      ring
    rw [← harg, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq_eq_abs, abs_of_pos hq0]
  rw [← hfactor]
  push_cast
  ring

/-- The holomorphic exterior sum for any finite family of nuclei. -/
theorem continuumRadialPotential_remainder {m : ℕ} (r a b Z : Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i) (ha : ∀ i, |a i| ≤ r i)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ (r i)^2) (hZ : ∀ i, 0 ≤ Z i)
    (q : ℂ) (hq : ∀ i, 4*r i+1 ≤ ‖q‖) :
    ‖(∑ i, -(Z i : ℂ) * continuumRadialInverseDistance (a i) (b i) q) +
      (∑ i, (Z i : ℂ)) * q⁻¹‖ ≤ (∑ i, 6 * Z i * r i) / ‖q‖^2 := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i, ‖-(Z i : ℂ) * continuumRadialInverseDistance (a i) (b i) q +
      (Z i : ℂ) * q⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ i, (6 * Z i * r i) / ‖q‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [show -(Z i : ℂ) * continuumRadialInverseDistance (a i) (b i) q +
        (Z i : ℂ) * q⁻¹ = -(Z i : ℂ) *
          (continuumRadialInverseDistance (a i) (b i) q - q⁻¹) by ring,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hZ i)]
      calc
        _ ≤ Z i * (6*r i/‖q‖^2) := mul_le_mul_of_nonneg_left
          (continuumRadialInverseDistance_remainder (hr i) (ha i) (hb i) (hb' i) (hq i)) (hZ i)
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_div]

end MolecularGround
