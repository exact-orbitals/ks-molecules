module

public import MolecularGround.Fractional.TrimerLogGradientTest
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A concrete smooth cutoff localizes a crossing annulus to a narrow
strip of the projected channel. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A smooth bump equal to one for `|t| ≤ 1/2` and vanishing for `|t| ≥ 1`. -/
def logStripProfile (t : ℝ) : ℝ := Real.smoothTransition ((4 / 3) * (1 - t ^ 2))

theorem logStripProfile_contDiff : ContDiff ℝ ∞ logStripProfile := by
  unfold logStripProfile
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

theorem logStripProfile_mem (t : ℝ) : logStripProfile t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem logStripProfile_zero {t : ℝ} (ht : 1 ≤ |t|) : logStripProfile t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) ht 2
  rw [sq_abs] at h
  linarith

theorem logStripProfile_one {t : ℝ} (ht : |t| ≤ 1 / 2) : logStripProfile t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs] at h
  linarith

private theorem logStripProfile_deriv_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t, |deriv logStripProfile t| ≤ L := by
  have hs : ContDiff ℝ ((0 : ℕ∞ω) + 1) logStripProfile := logStripProfile_contDiff.of_le (by simp)
  have hCont := hs.deriv'.continuous
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨|L|, abs_nonneg _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact (hL t ht).trans (le_abs_self L)
  · have ht' : 1 < |t| := by
      apply lt_of_not_ge
      intro h
      exact ht (abs_le.mp h)
    have he : logStripProfile =ᶠ[𝓝 t] fun _ => 0 := by
      have hn : {y : ℝ | 1 < |y|} ∈ 𝓝 t :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds ht'
      exact Filter.Eventually.mono hn fun y hy => logStripProfile_zero (show 1 < |y| from hy).le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact abs_nonneg _

/-- The actual product cutoff used in the logarithmic-strip argument. -/
def logStripCutoff (θ B : R3 → ℝ) (η : ℝ) (x : R3) : ℝ :=
  θ x * logStripProfile (B x / η)

theorem logStripCutoff_support {θ B : R3 → ℝ} {η : ℝ} (hη : 0 < η) :
    Function.support (logStripCutoff θ B η) ⊆ Function.support θ ∩ {x | |B x| < η} := by
  intro x hx
  have hθ : θ x ≠ 0 := fun h => hx (by simp [logStripCutoff, h])
  have hp : |B x| < η := by
    apply lt_of_not_ge
    intro h
    apply hx
    have hz : 1 ≤ |B x / η| := by rw [abs_div, abs_of_pos hη]; exact (le_div_iff₀ hη).2 (by simpa)
    simp [logStripCutoff, logStripProfile_zero hz]
  exact ⟨hθ, hp⟩

theorem logStripCutoff_eq_one {θ B : R3 → ℝ} {η : ℝ} (hη : 0 < η) {x : R3}
    (hθ : θ x = 1) (hB : |B x| ≤ η / 2) : logStripCutoff θ B η x = 1 := by
  have hp : |B x / η| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hη]
    apply (div_le_iff₀ hη).2
    linarith
  simp [logStripCutoff, hθ, logStripProfile_one hp]

theorem isTest_logStripCutoff {Ω : Set R3} (hΩ : IsOpen Ω) {θ B : R3 → ℝ}
    (hθ : IsTest θ) (hS : tsupport θ ⊆ Ω) (hB : ContDiffOn ℝ ∞ B Ω) (η : ℝ) :
    IsTest (logStripCutoff θ B η) ∧ tsupport (logStripCutoff θ B η) ⊆ Ω := by
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun x => ?_, hθ.compact.mul_right⟩, tsupport_mul_subset_left.trans hS⟩
  by_cases hx : x ∈ Ω
  · have hP := logStripProfile_contDiff.comp_contDiffOn (hB.div_const η)
    exact hθ.smooth.contDiffAt.mul (hP.contDiffAt (hΩ.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds (fun h => hx (hS h))] with y hy
    simp [logStripCutoff, image_eq_zero_of_notMem_tsupport hy]

private theorem partialDeriv_profile {θ B : R3 → ℝ} {η : ℝ} {x : R3}
    (hθ : DifferentiableAt ℝ θ x) (hB : DifferentiableAt ℝ B x) (i : Fin 3) :
    partialDeriv i (logStripCutoff θ B η) x =
      logStripProfile (B x / η) * partialDeriv i θ x +
        θ x * ((deriv logStripProfile (B x / η) / η) * partialDeriv i B x) := by
  have hDiv : DifferentiableAt ℝ (fun y => B y / η) x := by
    simp only [div_eq_mul_inv]
    change DifferentiableAt ℝ (B * (fun _ => η⁻¹)) x
    exact hB.mul (differentiableAt_const η⁻¹)
  have hDS := (logStripProfile_contDiff.differentiable (by simp) (B x / η))
  have hPd : DifferentiableAt ℝ (fun y => logStripProfile (B y / η)) x := by
    change DifferentiableAt ℝ (logStripProfile ∘ (fun y => B y / η)) x
    exact hDS.comp x hDiv
  have hp : partialDeriv i (fun y => logStripProfile (B y / η)) x =
      (deriv logStripProfile (B x / η) / η) * partialDeriv i B x := by
    unfold partialDeriv
    rw [show (fun y => logStripProfile (B y / η)) = logStripProfile ∘ (fun y => B y / η) from rfl,
      fderiv_comp x hDS hDiv, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
    rw [show (fun y => B y / η) = B * (fun _ => η⁻¹) by ext y; exact div_eq_mul_inv _ _,
      fderiv_mul hB (differentiableAt_const _)]
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  exact (partialDeriv_mul hθ hPd i).trans (by rw [hp]; ring)

/-- The product cutoff costs the background annular bump plus the local
projected-gradient energy scaled by the inverse squared strip width. -/
theorem logStripCutoff_kinetic_bound :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {Ω U : Set R3} (hΩ : IsOpen Ω) (hU : MeasurableSet U)
        {θ B : R3 → ℝ} {η : ℝ}, 0 < η → IsTest θ → tsupport θ ⊆ U → U ⊆ Ω →
        (∀ x, θ x ∈ Icc (0 : ℝ) 1) → ContDiffOn ℝ ∞ B Ω →
        IntegrableOn (fun x => ∑ i, partialDeriv i B x ^ 2) U →
        kinetic (logStripCutoff θ B η) ≤
          2 * kinetic θ + 2 * (L / η) ^ 2 * ∫ x in U, ∑ i, partialDeriv i B x ^ 2 := by
  obtain ⟨L, hL, hBound⟩ := logStripProfile_deriv_bound
  refine ⟨L, hL, fun {Ω U} hΩ hU {θ B η} hη hθ hS hUΩ hθrange hB hBI => ?_⟩
  let χ := logStripCutoff θ B η
  have hχ : IsTest χ := (isTest_logStripCutoff hΩ hθ (hS.trans hUΩ) hB η).1
  let Q (x : R3) := ∑ i, partialDeriv i B x ^ 2
  let P (x : R3) := ∑ i, partialDeriv i θ x ^ 2
  have hQ : Integrable (U.indicator Q) := (integrable_indicator_iff hU).2 hBI
  have hP : Integrable P := integrable_finsetSum _ fun i _ => by
    simpa only [Real.norm_eq_abs, sq_abs] using hθ.integrable_partialDeriv_sq i
  have hχI : Integrable (fun x => ∑ i, partialDeriv i χ x ^ 2) :=
    integrable_finsetSum _ fun i _ => by
      simpa only [Real.norm_eq_abs, sq_abs] using hχ.integrable_partialDeriv_sq i
  have hb : (∫ x, ∑ i, partialDeriv i χ x ^ 2) ≤
      ∫ x, 2 * P x + (2 * (L / η) ^ 2) * (U.indicator Q) x := by
    apply integral_mono hχI ((hP.const_mul 2).add (hQ.const_mul (2 * (L / η) ^ 2)))
    intro x
    change (∑ i, partialDeriv i χ x ^ 2) ≤ 2 * P x + (2 * (L / η) ^ 2) * (U.indicator Q) x
    by_cases hx : x ∈ tsupport θ
    · have hxU := hS hx
      have hθd := hθ.smooth.differentiable (by simp) x
      have hBd := (hB.contDiffAt (hΩ.mem_nhds (hUΩ hxU))).differentiableAt (by simp)
      rw [indicator_of_mem hxU]
      unfold P Q
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hD : |deriv logStripProfile (B x / η) / η| ≤ L / η := by
        rw [abs_div, abs_of_pos hη]
        exact div_le_div_of_nonneg_right (hBound _) hη.le
      have hθabs : |θ x| ≤ 1 := by rw [abs_of_nonneg (hθrange x).1]; exact (hθrange x).2
      have hψabs : |logStripProfile (B x / η)| ≤ 1 := by
        rw [abs_of_nonneg (logStripProfile_mem _).1]
        exact (logStripProfile_mem _).2
      have hL1 : (logStripProfile (B x / η) * partialDeriv i θ x) ^ 2 ≤
          partialDeriv i θ x ^ 2 := by
        rw [mul_pow]
        have hs := pow_le_pow_left₀ (abs_nonneg _) hψabs 2
        rw [sq_abs, one_pow] at hs
        nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (partialDeriv i θ x))]
      have hL2 : (θ x * ((deriv logStripProfile (B x / η) / η) * partialDeriv i B x)) ^ 2 ≤
          (L / η) ^ 2 * partialDeriv i B x ^ 2 := by
        rw [mul_pow, mul_pow]
        have hs := pow_le_pow_left₀ (abs_nonneg _) hD 2
        have hts := pow_le_pow_left₀ (abs_nonneg _) hθabs 2
        rw [sq_abs] at hs
        rw [sq_abs, one_pow] at hts
        calc
          _ ≤ 1 * ((deriv logStripProfile (B x / η) / η) ^ 2 * partialDeriv i B x ^ 2) :=
            mul_le_mul_of_nonneg_right hts (by positivity)
          _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      change partialDeriv i (logStripCutoff θ B η) x ^ 2 ≤ _
      rw [partialDeriv_profile hθd hBd i]
      nlinarith [sq_nonneg (logStripProfile (B x / η) * partialDeriv i θ x -
        θ x * ((deriv logStripProfile (B x / η) / η) * partialDeriv i B x))]
    · have hχx : x ∉ tsupport χ := fun h => hx (tsupport_mul_subset_left h)
      simp only [partialDeriv_eq_zero_of_notMem_tsupport hχx, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero]
      have hQnonneg : 0 ≤ (U.indicator Q) x :=
        indicator_nonneg (fun y _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) x
      exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (mul_nonneg (by positivity) hQnonneg)
  rw [integral_add (hP.const_mul 2) (hQ.const_mul (2 * (L / η) ^ 2)),
    integral_const_mul, integral_const_mul, integral_indicator hU] at hb
  exact hb

end MolecularGround.Fractional.ReciprocalCrossing
