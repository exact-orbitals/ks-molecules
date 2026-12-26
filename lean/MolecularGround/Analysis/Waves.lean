module

public import MolecularGround.Analysis.PartialDeriv
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Smoothness from integrals against waves

Let `G` be continuous with compact support. If its integrals against the waves `cos (κ · y + θ)`
decay faster than every power of `κ`, then `G` is smooth, by Fourier inversion
(`contDiff_of_waves`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace FourierTransform Real

@[expose] public noncomputable section

namespace MolecularGround

section Waves

variable {ι : Type*} [Fintype ι]

/-- A wave. -/
def wave (κ : EuclideanSpace ℝ ι) (θ : ℝ) (y : EuclideanSpace ℝ ι) : ℝ := Real.cos (⟪κ, y⟫_ℝ + θ)

lemma contDiff_wave (κ : EuclideanSpace ℝ ι) (θ : ℝ) : ContDiff ℝ ∞ (wave κ θ) :=
  Real.contDiff_cos.comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const)

lemma abs_wave_le (κ : EuclideanSpace ℝ ι) (θ : ℝ) (y : EuclideanSpace ℝ ι) : |wave κ θ y| ≤ 1 :=
  Real.abs_cos_le_one _

lemma partialDeriv_wave [DecidableEq ι] (κ : EuclideanSpace ℝ ι) (θ : ℝ) (c : ι)
    (y : EuclideanSpace ℝ ι) : partialDeriv c (wave κ θ) y = κ c * wave κ (θ + π / 2) y := by
  have h1 : HasFDerivAt (fun y => ⟪κ, y⟫_ℝ + θ) (innerSL ℝ κ) y :=
    (innerSL ℝ κ).hasFDerivAt.add_const θ
  have h2 := (Real.hasDerivAt_cos (⟪κ, y⟫_ℝ + θ)).comp_hasFDerivAt y h1
  rw [partialDeriv, show wave κ θ = Real.cos ∘ fun y => ⟪κ, y⟫_ℝ + θ from rfl, h2.fderiv, wave,
    ← add_assoc, Real.cos_add_pi_div_two]
  simp [EuclideanSpace.inner_single_right, mul_comm]

/-- The Fourier transform as two integrals against waves. -/
lemma fourier_eq_waves {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f) (κ : EuclideanSpace ℝ ι) :
    𝓕 f κ = (∫ y, wave ((2 * π) • κ) 0 y • f y) +
      (∫ y, wave ((2 * π) • κ) (π / 2) y • f y) * Complex.I := by
  have i1 : ∀ κ θ, Integrable fun y => wave κ θ y • f y := fun κ θ =>
    hf.bdd_smul 1 (contDiff_wave κ θ).continuous.aestronglyMeasurable
      (ae_of_all _ (abs_wave_le κ θ))
  rw [Real.fourier_eq', ← integral_mul_const, ← integral_add (i1 _ _) ((i1 _ _).mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h3 : -2 * π * ⟪y, κ⟫_ℝ = -(⟪(2 * π) • κ, y⟫_ℝ) := by
    rw [real_inner_smul_left, real_inner_comm]
    ring
  simp only [wave, h3, add_zero, Real.cos_add_pi_div_two, smul_eq_mul, Complex.real_smul]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- A function that decays faster than every power is integrable with every power. -/
lemma integrable_pow_mul_norm {g : EuclideanSpace ℝ ι → ℂ} (hg : AEStronglyMeasurable g volume)
    (h : ∀ m : ℕ, ∃ C, ∀ κ, ‖κ‖ ^ m * ‖g κ‖ ≤ C) (m : ℕ) :
    Integrable fun κ => ‖κ‖ ^ m * ‖g κ‖ := by
  set d := Module.finrank ℝ (EuclideanSpace ℝ ι) + 1 with hd
  obtain ⟨C, hC⟩ := h m
  obtain ⟨C', hC'⟩ := h (m + d)
  have i2 : Integrable fun κ : EuclideanSpace ℝ ι => (1 + ‖κ‖) ^ (-(d : ℝ)) :=
    integrable_one_add_norm (by simp [hd])
  refine (i2.const_mul (2 ^ (d - 1) * (C + C'))).mono' (by fun_prop) (ae_of_all _ fun κ => ?_)
  have h5 : (0 : ℝ) < 1 + ‖κ‖ := by positivity
  have h6 : (1 + ‖κ‖) ^ d ≤ 2 ^ (d - 1) * (1 + ‖κ‖ ^ d) := by
    simpa using add_pow_le zero_le_one (norm_nonneg κ) d
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h5.le, ← div_eq_mul_inv, le_div_iff₀
    (by positivity), Real.rpow_natCast]
  calc _ ≤ ‖κ‖ ^ m * ‖g κ‖ * (2 ^ (d - 1) * (1 + ‖κ‖ ^ d)) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 2 ^ (d - 1) * (‖κ‖ ^ m * ‖g κ‖ + ‖κ‖ ^ (m + d) * ‖g κ‖) := by ring
    _ ≤ _ := by
      gcongr
      exacts [hC κ, hC' κ]

end Waves

/-- The sum of the lengths of the components. -/
def size (κ : R3) : ℝ := ∑ c, |κ c|

lemma size_nonneg (κ : R3) : 0 ≤ size κ := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma norm_le_size (κ : R3) : ‖κ‖ ≤ size κ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨size_nonneg κ, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- **Smoothness from integrals against waves.** -/
theorem contDiff_of_waves {G : R3 → ℝ} (hG : Continuous G) (hc : HasCompactSupport G)
    (h : ∀ m : ℕ, ∃ C, ∀ κ θ, size κ ^ m * |∫ y, wave κ θ y * G y| ≤ C) : ContDiff ℝ ∞ G := by
  let f : R3 → ℂ := fun y => (G y : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp hG
  have hfc : HasCompactSupport f := hc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  have hf1 : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have h1 : ∀ κ, ‖𝓕 f κ‖ ≤ |∫ y, wave ((2 * π) • κ) 0 y * G y| +
      |∫ y, wave ((2 * π) • κ) (π / 2) y * G y| := fun κ => by
    have h2 : ∀ θ, ∫ y, wave ((2 * π) • κ) θ y • f y =
        ((∫ y, wave ((2 * π) • κ) θ y * G y : ℝ) : ℂ) := fun θ => by
      rw [← integral_complex_ofReal]
      simp [f]
    rw [fourier_eq_waves hf1, h2, h2]
    refine (norm_add_le _ _).trans ?_
    simp
  -- so it decays faster than every power
  have h2 : ∀ m : ℕ, ∃ C, ∀ κ, ‖κ‖ ^ m * ‖𝓕 f κ‖ ≤ C := fun m => by
    obtain ⟨C, hC⟩ := h m
    refine ⟨C + C, fun κ => ?_⟩
    have h3 : ‖κ‖ ≤ size ((2 * π) • κ) := by
      refine le_trans ?_ (norm_le_size _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
    calc _ ≤ size ((2 * π) • κ) ^ m * (|∫ y, wave ((2 * π) • κ) 0 y * G y| +
          |∫ y, wave ((2 * π) • κ) (π / 2) y * G y|) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h3 m) (h1 κ) (norm_nonneg _)
          (pow_nonneg (size_nonneg _) m)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (hC _ _) (hC _ _)
  have h3 : Continuous (𝓕 f) := (Real.contDiff_fourier (N := 0) fun m _ => by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hfc.norm.mul_left).continuous
  have h4 := integrable_pow_mul_norm h3.aestronglyMeasurable h2
  -- Fourier inversion
  have h5 : Integrable (𝓕 f) := (integrable_norm_iff h3.aestronglyMeasurable).1 (by
    simpa using h4 0)
  have h6 : f = fun y => 𝓕 (𝓕 f) (-y) := by
    funext y
    rw [← Real.fourierInv_eq_fourier_neg, hf.fourierInv_fourier_eq hf1 h5]
  have h7 : ContDiff ℝ ∞ f := by
    rw [h6]
    exact (Real.contDiff_fourier fun m _ => h4 m).comp contDiff_neg
  exact Complex.reCLM.contDiff.comp h7

end MolecularGround
