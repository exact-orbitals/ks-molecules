module

public import MolecularGround.Fractional.TrimerCrossingSliceEstimates

/-! Signed neutral projection and ionic remainder at fixed geometry and mixture. -/

open Set
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Exact decomposition into the same normalized ionic state and its
orthogonal complement. The second sector enters only through its norm. -/
theorem taggedMixture_density_identity {ion F₃ : H} (hion : ‖ion‖ = 1) (F₂ : G)
    (t : ℝ) {w : ℝ} (hw : w ≠ 0) :
    ((1 - t) * ‖F₃‖ ^ 2 + t * ‖F₂‖ ^ 2) / w ^ 2 =
      let U := w⁻¹ • F₃
      let B := ⟪ion, U⟫_ℝ
      (1 - t) * B ^ 2 + ((1 - t) * ‖U - B • ion‖ ^ 2 + t * ‖w⁻¹ • F₂‖ ^ 2) := by
  let U : H := w⁻¹ • F₃
  let B : ℝ := ⟪ion, U⟫_ℝ
  have hP : ‖U - B • ion‖ ^ 2 = ‖U‖ ^ 2 - B ^ 2 := by
    rw [norm_sub_sq_real, norm_smul B ion, hion, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm ion U]
    change ‖U‖ ^ 2 - 2 * (B * B) + B ^ 2 = _
    ring
  change _ = (1 - t) * B ^ 2 + ((1 - t) * ‖U - B • ion‖ ^ 2 + t * ‖w⁻¹ • F₂‖ ^ 2)
  rw [hP]
  simp only [U, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hw]
  ring

/-- A norm-square estimate with no division by the signed projection.
It uses both physical sector weights at the fixed mixture. -/
theorem physicalAmplitude_crossingBounds {A w r B E t M : ℝ}
    (hA : 0 ≤ A) (hw : 0 < w) (hr : 0 < r) (ht : 0 ≤ 1 - t) (hM : 0 ≤ M)
    (hE : 0 ≤ E ∧ E ≤ (M / r ^ 2) ^ 2)
    (hEq : (A / w) ^ 2 = (1 - t) * B ^ 2 + E) :
    Real.sqrt (1 - t) * w * |B| ≤ A ∧
      (B = 0 → A ≤ M * (w / r ^ 2)) := by
  have hRoot : (Real.sqrt (1 - t)) ^ 2 = 1 - t := Real.sq_sqrt ht
  have hLower : Real.sqrt (1 - t) * |B| ≤ A / w := by
    apply (sq_le_sq₀ (by positivity) (div_nonneg hA hw.le)).mp
    rw [hEq, mul_pow, sq_abs, hRoot]
    exact le_add_of_nonneg_right hE.1
  constructor
  · have H := (le_div_iff₀ hw).mp hLower
    calc _ = Real.sqrt (1 - t) * |B| * w := by ring
         _ ≤ _ := H
  · intro hB
    rw [hB, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_add] at hEq
    have hUpper : A / w ≤ M / r ^ 2 := by
      apply (sq_le_sq₀ (div_nonneg hA hw.le) (by positivity)).mp
      exact hEq.trans_le hE.2
    calc
      A ≤ M / r ^ 2 * w := (div_le_iff₀ hw).mp hUpper
      _ = M * (w / r ^ 2) := by ring

/-- The same zero-mode orbital comparison supplies the reciprocal envelope,
the root bound, and the displaced point bound. -/
theorem oddOrbital_crossingBounds {A h w r B E t M c C : ℝ}
    (hA : 0 ≤ A) (hw : 0 < w) (hr : 0 < r) (ht : t < 1) (hM : 0 ≤ M)
    (hc : 0 < c) (hC : 0 ≤ C) (hCompare : c * A ≤ h ∧ h ≤ C * A)
    (hE : 0 ≤ E ∧ E ≤ (M / r ^ 2) ^ 2)
    (hEq : (A / w) ^ 2 = (1 - t) * B ^ 2 + E) :
    (c * Real.sqrt (1 - t)) * w * |B| ≤ h ∧
      (B = 0 → h ≤ (C * M) * (w / r ^ 2)) ∧
      0 ≤ (w / r ^ 2) / (w / r ^ 2 + h) ∧
      (w / r ^ 2) / (w / r ^ 2 + h) ≤
        (1 + ((c * Real.sqrt (1 - t)) * r ^ 2) * |B|)⁻¹ := by
  obtain ⟨hLow, hUp⟩ := physicalAmplitude_crossingBounds hA hw hr (sub_nonneg.mpr ht.le)
    hM hE hEq
  have hL : (c * Real.sqrt (1 - t)) * w * |B| ≤ h := by
    exact (by
      convert mul_le_mul_of_nonneg_left hLow hc.le using 1; ring :
      (c * Real.sqrt (1 - t)) * w * |B| ≤ c * A).trans hCompare.1
  have hh : 0 ≤ h := (mul_nonneg hc.le hA).trans hCompare.1
  refine ⟨hL, fun hB => ?_, by positivity, reciprocalWeight_upper hr hw (by positivity) hL⟩
  exact hCompare.2.trans (by
    convert mul_le_mul_of_nonneg_left (hUp hB) hC using 1; ring)

/-- The even ionic reference profile in the reviewed scaled trimer chart. -/
def signedEvenReference (κ ζ ξ : ℝ) : ℝ :=
  Real.exp (κ * ξ / Real.sqrt 3) -
    Real.exp (-(κ * ξ) / (2 * Real.sqrt 3)) * Real.cosh (κ * ζ / 2)

theorem signedEvenReference_deriv (κ ζ ξ : ℝ) :
    HasDerivAt (signedEvenReference κ ζ)
      ((κ / Real.sqrt 3) * Real.exp (κ * ξ / Real.sqrt 3) +
        (κ / (2 * Real.sqrt 3)) *
          Real.exp (-(κ * ξ) / (2 * Real.sqrt 3)) * Real.cosh (κ * ζ / 2)) ξ := by
  have h₁ : HasDerivAt (fun x : ℝ => (κ / Real.sqrt 3) * x) (κ / Real.sqrt 3) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (κ / Real.sqrt 3)
  have h₂ : HasDerivAt (fun x : ℝ => (-(κ / (2 * Real.sqrt 3))) * x)
      (-(κ / (2 * Real.sqrt 3))) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (-(κ / (2 * Real.sqrt 3)))
  have h₁' : (fun x : ℝ => (κ / Real.sqrt 3) * x) = fun x => κ * x / Real.sqrt 3 := by
    funext x
    ring
  have h₂' : (fun x : ℝ => (-(κ / (2 * Real.sqrt 3))) * x) =
      fun x => -(κ * x) / (2 * Real.sqrt 3) := by
    funext x
    ring
  rw [h₁'] at h₁
  rw [h₂'] at h₂
  unfold signedEvenReference
  convert h₁.exp.sub (h₂.exp.mul_const (Real.cosh (κ * ζ / 2))) using 1; ring

/-- Quantitative transverse slope of the reference. This holds on the
entire interval to the right of the left endpoint. -/
theorem signedEvenReference_slope {κ ζ l ξ : ℝ} (hκ : 0 < κ) (hl : l ≤ ξ) :
    (κ / Real.sqrt 3) * Real.exp (κ * l / Real.sqrt 3) ≤ deriv (signedEvenReference κ ζ) ξ := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have h : κ * l / Real.sqrt 3 ≤ κ * ξ / Real.sqrt 3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hκ.le) hs.le
  rw [(signedEvenReference_deriv κ ζ ξ).deriv]
  have hpos : 0 ≤ (κ / (2 * Real.sqrt 3)) *
          Real.exp (-(κ * ξ) / (2 * Real.sqrt 3)) * Real.cosh (κ * ζ / 2) :=
    mul_nonneg (by positivity) (Real.cosh_pos _).le
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (div_nonneg hκ.le hs.le)).trans
    (le_add_of_nonneg_right hpos)

theorem signedEvenReference_left {κ ζ : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ) :
    signedEvenReference κ ζ 0 < 0 := by
  have h := Real.one_lt_cosh.mpr (show κ * ζ / 2 ≠ 0 by positivity)
  simpa [signedEvenReference, sub_neg] using h

/-- Strict signed side values and the derivative error transfer to an
actual root and a strictly positive slope of the projected channel. -/
theorem signedRoot_of_referenceErrors {B P : ℝ → ℝ} {l u ε d : ℝ} (hlu : l < u)
    (hB : ContinuousOn B (Icc l u))
    (hleft : P l < -ε) (hright : ε < P u)
    (heL : |B l - P l| ≤ ε) (heU : |B u - P u| ≤ ε)
    (hP' : ∀ ξ ∈ interior (Icc l u), d + ε ≤ deriv P ξ)
    (hErr : ∀ ξ ∈ interior (Icc l u), |deriv B ξ - deriv P ξ| ≤ ε) :
    (∃ root ∈ Ioo l u, B root = 0) ∧ ∀ ξ ∈ interior (Icc l u), d ≤ deriv B ξ := by
  have hLs : B l < 0 := by linarith [(abs_le.mp heL).2]
  have hUs : 0 < B u := by linarith [(abs_le.mp heU).1]
  obtain ⟨root, hr, hRoot⟩ := intermediate_value_Icc hlu.le hB
    (show 0 ∈ Icc (B l) (B u) from ⟨hLs.le, hUs.le⟩)
  refine ⟨⟨root, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hRoot⟩, ?_⟩
  · intro e
    rw [← e] at hRoot
    exact hLs.ne hRoot
  · intro e
    rw [e] at hRoot
    exact hUs.ne' hRoot
  · intro ξ hξ
    linarith [(abs_le.mp (hErr ξ hξ)).1, hP' ξ hξ]

end MolecularGround.Fractional.ReciprocalCrossing
