module

public import MolecularGround.Fractional.TrimerLabeledModes

/-! Real phase normalization on the exact neutral fixed-spin line. -/

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

/-- Equal-norm real configurations admit a sign-normalized line comparison.
The line coefficient is real because the error is orthogonal to the exact
real neutral component. -/
theorem real_line_sign {U V W : HeatSpace} {a : ℂ}
    (hU : ∀ᵐ x, (U x).im = 0) (hV : ∀ᵐ x, (V x).im = 0)
    (hV₀ : V ≠ 0) (hMass : ‖U‖ = ‖V‖)
    (hUV : U = a • V + W) (hOrth : ⟪V,W⟫_ℂ = 0) :
    ∃ b : ℝ, (b = 1 ∨ b = -1) ∧
      ‖a - (b : ℂ)‖ * ‖V‖ ≤ ‖W‖ ∧ ‖U - (b : ℂ) • V‖ ≤ 2 * ‖W‖ := by
  have hI : (⟪V,U⟫_ℂ).im = 0 := by
    have hi := inner_eq_integral_of_ae (𝕜 := ℂ) (Filter.EventuallyEq.rfl (f := (V : Config 3 → ℂ)))
      (Filter.EventuallyEq.rfl (f := (U : Config 3 → ℂ)))
    rw [hi]
    have hh := L2.integrable_inner (𝕜 := ℂ) V U
    change Complex.imCLM (∫ x : Config 3, ⟪V x,U x⟫_ℂ) = 0
    rw [← Complex.imCLM.integral_comp_comm hh]
    apply integral_eq_zero_of_ae
    filter_upwards [hU,hV] with x h₁ h₂
    change (⟪V x,U x⟫_ℂ).im = (0 : ℝ)
    rw [RCLike.inner_apply']
    simp [Complex.mul_im,h₁,h₂]
  rw [hUV,inner_add_right,inner_smul_right,hOrth,add_zero] at hI
  have hg : (⟪V,V⟫_ℂ).im = 0 := by
    have he : ⟪V,V⟫_ℂ = ((‖V‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) V)
    rw [he, Complex.ofReal_im]
  have hg' : 0 < (⟪V,V⟫_ℂ).re := by
    change 0 < RCLike.re ⟪V,V⟫_ℂ
    rw [inner_self_eq_norm_sq]
    positivity
  rw [Complex.mul_im,hg,mul_zero,zero_add] at hI
  have ha : a.im = 0 := (mul_eq_zero.mp hI).resolve_right hg'.ne'
  have ha' : a = (a.re : ℂ) := Complex.ext rfl (ha.trans (Complex.ofReal_im a.re).symm)
  let b : ℝ := if 0 ≤ a.re then 1 else -1
  have hb : b = 1 ∨ b = -1 := by unfold b; split_ifs <;> simp
  have hPhase : ‖a - (b : ℂ)‖ = |‖a‖ - 1| := by
    rw [ha',← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real]
    unfold b
    split_ifs with h
    · simp only [Real.norm_eq_abs, abs_of_nonneg h]
    · simp only [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge h)]
      rw [← abs_neg (-a.re - 1)]
      congr 1
      ring
  have hLow : ‖a • V‖ = ‖a‖ * ‖V‖ := norm_smul _ _
  have hW : U - a • V = W := by rw [hUV]; abel
  have h := abs_norm_sub_norm_le U (a • V)
  rw [hW,hMass,hLow,show ‖V‖ - ‖a‖ * ‖V‖ = (1 - ‖a‖) * ‖V‖ by ring,
    abs_mul, abs_of_nonneg (norm_nonneg V), abs_sub_comm 1, ← hPhase] at h
  refine ⟨b,hb,h,?_⟩
  rw [hUV,add_sub_right_comm,← sub_smul]
  exact (norm_add_le _ _).trans (by rw [norm_smul]; linarith only [h])

end MolecularGround.Fractional.Trimer
