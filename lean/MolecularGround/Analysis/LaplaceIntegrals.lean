module

public import MolecularGround.MainDefinitions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrals against `e^{-κ|y|}`

The derivative in `κ` of `∫ e^{-κ|y|} a(y) dy`, and the inequality of Cauchy and Schwarz with the
power of `κ` that belongs to a power of `|y|`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- The integral `∫ e^{-κ|y|} a(y) dy`. -/
def laplaceIntegral (a : R3 → ℂ) (κ : ℝ) : ℂ := ∫ y, Real.exp (-(κ * ‖y‖)) • a y

/-- The norm in `L²`. -/
def l2Norm (u : R3 → ℂ) : ℝ := (eLpNorm u 2 volume).toReal

lemma l2Norm_nonneg (u : R3 → ℂ) : 0 ≤ l2Norm u := ENNReal.toReal_nonneg

lemma l2Norm_add_mul_le {u u' : R3 → ℂ} (hu : MemLp u 2 volume) (hu' : MemLp u' 2 volume) (c : ℂ) :
    l2Norm (fun y => u y + c * u' y) ≤ l2Norm u + ‖c‖ * l2Norm u' := by
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu.eLpNorm_ne_top,
    (hu'.const_mul c).eLpNorm_ne_top⟩) (eLpNorm_add_le (f := u)
      (g := fun y => c * u' y) one_le_two)
  rw [ENNReal.toReal_add hu.eLpNorm_ne_top (hu'.const_mul c).eLpNorm_ne_top] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  change (eLpNorm (c • u') 2 volume).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
  rfl

variable {a b u : R3 → ℂ} {r : ℝ}

lemma integrable_exp_smul (ha : Integrable a volume) (hr : ∀ y, r < ‖y‖ → a y = 0) (κ : ℝ) :
    Integrable (fun y => Real.exp (-(κ * ‖y‖)) • a y) volume := by
  refine Integrable.mono (ha.norm.const_mul (Real.exp (|κ| * r)))
    ((by fun_prop : Continuous fun y : R3 =>
      Real.exp (-(κ * ‖y‖))).aestronglyMeasurable.smul ha.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rcases lt_or_ge r ‖y‖ with h | h
  · simp [hr y h]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul, norm_norm,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  gcongr
  calc -(κ * ‖y‖) ≤ |κ * ‖y‖| := neg_le_abs _
    _ = |κ| * ‖y‖ := by rw [abs_mul, abs_norm]
    _ ≤ |κ| * r := by gcongr

/-- `d/dκ ∫ e^{-κ|y|} a = -∫ e^{-κ|y|} |y| a`. -/
theorem hasDerivAt_laplaceIntegral (ha : Integrable a volume) (hr : ∀ y, r < ‖y‖ → a y = 0)
    (κ : ℝ) :
    HasDerivAt (laplaceIntegral a) (-laplaceIntegral (fun y => ‖y‖ • a y) κ) κ := by
  have h1 : ∀ y : R3, ‖y‖ * ‖a y‖ ≤ |r| * ‖a y‖ := fun y => by
    rcases lt_or_ge r ‖y‖ with h | h
    · simp [hr y h]
    · gcongr; exact h.trans (le_abs_self r)
  have ha' : Integrable (fun y => ‖y‖ • a y) volume := by
    refine (ha.norm.const_mul |r|).mono (continuous_norm.aestronglyMeasurable.smul
      ha.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    simpa [norm_smul] using h1 y
  rw [laplaceIntegral, ← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball κ 1)
    (F' := fun κ y => -(Real.exp (-(κ * ‖y‖)) • ‖y‖ • a y))
    (bound := fun y => Real.exp ((|κ| + 1) * |r|) * (|r| * ‖a y‖)) (Metric.ball_mem_nhds κ one_pos)
    (Eventually.of_forall fun κ => (integrable_exp_smul ha hr κ).aestronglyMeasurable)
    (integrable_exp_smul ha hr κ) (integrable_exp_smul (r := r) ha' (fun y hy => by simp [hr y hy])
      κ).neg.aestronglyMeasurable (ae_of_all _ fun y κ' hκ' => ?_)
    ((ha.norm.const_mul _).const_mul _) (ae_of_all _ fun y κ' _ => ?_)).2
  · rw [norm_neg, norm_smul, norm_smul, norm_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases lt_or_ge r ‖y‖ with h | h
    · simp [hr y h]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (h1 y) (by positivity) (Real.exp_nonneg _)
    have h2 : |κ'| ≤ |κ| + 1 := by
      have h3 := abs_sub_abs_le_abs_sub κ' κ
      rw [Metric.mem_ball, Real.dist_eq] at hκ'
      linarith
    calc -(κ' * ‖y‖) ≤ |κ' * ‖y‖| := neg_le_abs _
      _ = |κ'| * ‖y‖ := by rw [abs_mul, abs_norm]
      _ ≤ _ := by gcongr; exact h.trans (le_abs_self r)
  · have h2 : HasDerivAt (fun κ : ℝ => Real.exp (-(κ * ‖y‖)))
        (Real.exp (-(κ' * ‖y‖)) * -(1 * ‖y‖)) κ' :=
      (((hasDerivAt_id κ').mul_const ‖y‖).neg).exp
    refine (h2.smul_const (a y)).congr_deriv ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    ring

/-- The integral of a power of `|y|` with an exponential. -/
lemma integral_rpow_norm_mul_exp {s : ℝ} (hs : -3 < s) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun y : R3 => ‖y‖ ^ s * Real.exp (-(κ * ‖y‖))) volume ∧
      ∫ y : R3, ‖y‖ ^ s * Real.exp (-(κ * ‖y‖)) =
        3 * volume.real (Metric.ball (0 : R3) 1) * Real.Gamma (s + 3) * κ ^ (-(s + 3)) := by
  have h1 : ∀ x ∈ Ioi (0 : ℝ), x ^ (Module.finrank ℝ R3 - 1) • (x ^ s * Real.exp (-(κ * x))) =
      x ^ (s + 3 - 1) * Real.exp (-(κ * x)) := fun x hx => by
    rw [smul_eq_mul, ← mul_assoc, finrank_euclideanSpace_fin, ← Real.rpow_natCast,
      ← Real.rpow_add hx]
    norm_num
    ring_nf
  constructor
  · refine (integrable_fun_norm_addHaar volume
      (f := fun x : ℝ => x ^ s * Real.exp (-(κ * x)))).2 ?_
    refine IntegrableOn.congr_fun ?_ (fun x hx => (h1 x hx).symm) measurableSet_Ioi
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s + 3 - 1) (b := κ)
      (by linarith) one_pos hκ
    simpa [neg_mul] using h2
  · rw [integral_fun_norm_addHaar volume (fun x : ℝ => x ^ s * Real.exp (-(κ * x))),
      setIntegral_congr_fun measurableSet_Ioi h1,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hκ, one_div, Real.inv_rpow hκ.le,
      ← Real.rpow_neg hκ.le]
    simp
    ring

/-- **Cauchy–Schwarz with the power of `κ`.** -/
theorem exists_norm_laplaceIntegral_le {s : ℝ} (hs : -(3 / 2) < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b u : R3 → ℂ) (M : ℝ), 0 ≤ M → (∀ y, ‖b y‖ ≤ M * ‖y‖ ^ s) → MemLp u 2 volume →
      ∀ κ, 0 < κ → ‖laplaceIntegral (fun y => b y * u y) κ‖ ≤
        C * (M * l2Norm u) * κ ^ (-(s + 3 / 2)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 3 * volume.real (Metric.ball (0 : R3) 1) * Real.Gamma (2 * s + 3) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    have := Real.Gamma_nonneg_of_nonneg (show 0 ≤ 2 * s + 3 by linarith)
    rw [hc]; positivity
  refine ⟨Real.sqrt (c * 2 ^ (-(2 * s + 3))), Real.sqrt_nonneg _, fun b u M hM hb hu κ hκ => ?_⟩
  obtain ⟨h1, h2⟩ := integral_rpow_norm_mul_exp (s := 2 * s) (by linarith)
    (show 0 < 2 * κ by linarith)
  set w : R3 → ℝ := fun y => ‖y‖ ^ s * Real.exp (-(κ * ‖y‖)) with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => by positivity
  have hw2 : ∀ y, w y ^ 2 = ‖y‖ ^ (2 * s) * Real.exp (-(2 * κ * ‖y‖)) := fun y => by
    rw [hw, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    push_cast
    ring_nf
  have hwm : AEStronglyMeasurable w volume := by
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_norm.pow_const s).mul (by fun_prop)
  have hwL : MemLp w 2 volume := by
    rw [memLp_two_iff_integrable_sq hwm]
    exact h1.congr (ae_of_all _ fun y => (hw2 y).symm)
  have h3 : ∫ y, w y * ‖u y‖ ≤ Real.sqrt (∫ y, w y ^ 2) * l2Norm u := by
    have h4 := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure R3)) (f := w)
      (g := fun y => ‖u y‖) (Real.HolderConjugate.two_two) (by simpa using hwL)
      (by simpa using hu.norm)
    have h5 : l2Norm u = (∫ y, ‖u y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [l2Norm, hu.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
        ENNReal.toReal_ofReal (by positivity)]
      simp
    rw [h5, Real.sqrt_eq_rpow]
    simpa [abs_of_nonneg, hw0, Real.norm_of_nonneg] using h4
  have h6 : Integrable (fun y => w y * ‖u y‖) volume := by
    exact hwL.integrable_mul hu.norm
  calc ‖laplaceIntegral (fun y => b y * u y) κ‖ ≤ ∫ y, M * (w y * ‖u y‖) := by
        refine norm_integral_le_of_norm_le (h6.const_mul M) (ae_of_all _ fun y => ?_)
        rw [norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), hw]
        calc _ ≤ Real.exp (-(κ * ‖y‖)) * (M * ‖y‖ ^ s * ‖u y‖) := by gcongr; exact hb y
          _ = _ := by ring
    _ ≤ M * (Real.sqrt (∫ y, w y ^ 2) * l2Norm u) := by
        rw [integral_const_mul]; gcongr
    _ = _ := by
        have h7 : ∫ y, w y ^ 2 = c * 2 ^ (-(2 * s + 3)) * (κ ^ (-(s + 3 / 2))) ^ 2 := by
          simp only [hw2]
          rw [h2, ← hc, Real.mul_rpow (by norm_num) hκ.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hκ.le]
          push_cast
          ring_nf
        rw [h7, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring

end MolecularGround
