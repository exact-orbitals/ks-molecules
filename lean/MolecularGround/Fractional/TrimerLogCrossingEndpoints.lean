module

public import MolecularGround.Fractional.TrimerCrossingSliceEstimates

/-! The projected crossing slope and the odd-carrier comparison give
the doubling interval used by the logarithmic energy estimate. -/

open Set
open scoped Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A root upper estimate and a projected positive slope give a doubling
interval of length `K / r²`. The single displacement constant works at all
radii and latitudes with the same upper, lower and slope constants. -/
theorem logCrossing_doubling_at_displaced {C k d r l u root : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k) (hd : 0 < d) (hr : 0 < r)
    {B H w : ℝ → ℝ} (hRoot : root ∈ Icc l u) (hZero : B root = 0)
    (hB : ContinuousOn B (Icc l u)) (hBd : DifferentiableOn ℝ B (interior (Icc l u)))
    (hSlope : ∀ x ∈ interior (Icc l u), d ≤ deriv B x)
    (hUpper : H root ≤ C * (w root / r ^ 2))
    (hLower : let x := root + ((4 * C + 1) / (k * d)) / r ^ 2
      k * w x * |B x| ≤ H x)
    (hWeight : 0 < w root)
    (hMargin : root + ((4 * C + 1) / (k * d)) / r ^ 2 ≤ u)
    (hWeightComparison :
      w root ≤ 2 * w (root + ((4 * C + 1) / (k * d)) / r ^ 2)) :
    let K := (4 * C + 1) / (k * d)
    let x := root + K / r ^ 2
    root < x ∧ x ∈ Icc l u ∧ x - root = K / r ^ 2 ∧ 2 * H root ≤ H x := by
  let K := (4 * C + 1) / (k * d)
  let x := root + K / r ^ 2
  have hKd : 0 < k * d := mul_pos hk hd
  have hKP : 0 < K := div_pos (by positivity) hKd
  have hRP : 0 < r ^ 2 := by positivity
  have hdist : 0 < K / r ^ 2 := div_pos hKP hRP
  have hlt : root < x := lt_add_of_pos_right root hdist
  have hx : x ∈ Icc l u := ⟨hRoot.1.trans hlt.le, hMargin⟩
  have hdistEq : x - root = K / r ^ 2 := add_sub_cancel_left root _
  have hw : 0 ≤ w x := by
    have he : w root ≤ 2 * w x := hWeightComparison
    linarith
  have hProj := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hB hBd hSlope root hRoot x hx hlt.le
  rw [hZero, sub_zero, hdistEq] at hProj
  have hChoice : 2 * (2 * C) + 1 ≤ k * d * K := by
    dsimp [K]
    rw [mul_div_cancel₀ _ hKd.ne']
    linarith
  have hDisplaced := displacedOrbital_lower hr hw hk.le hLower hProj hChoice
  have hWeightComparison' : w root / r ^ 2 ≤ 2 * (w x / r ^ 2) :=
    (div_le_div_of_nonneg_right hWeightComparison hRP.le).trans_eq (mul_div_assoc _ _ _)
  refine ⟨hlt, hx, hdistEq, ?_⟩
  calc
    2 * H root ≤ 2 * (C * (w root / r ^ 2)) := mul_le_mul_of_nonneg_left hUpper (by norm_num)
    _ ≤ 2 * (C * (2 * (w x / r ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWeightComparison' hC) (by norm_num)
    _ ≤ (2 * (2 * C) + 1) * (w x / r ^ 2) := by
      have hh := div_nonneg hw hRP.le
      linarith
    _ ≤ H x := hDisplaced

/-- Full-interval lower bounds can in particular be used at the displaced endpoint. -/
theorem logCrossing_doubling_of_slope {C k d r l u root : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k) (hd : 0 < d) (hr : 0 < r)
    {B H w : ℝ → ℝ} (hRoot : root ∈ Icc l u) (hZero : B root = 0)
    (hB : ContinuousOn B (Icc l u)) (hBd : DifferentiableOn ℝ B (interior (Icc l u)))
    (hSlope : ∀ x ∈ interior (Icc l u), d ≤ deriv B x)
    (hUpper : H root ≤ C * (w root / r ^ 2))
    (hLower : ∀ x ∈ Icc l u, k * w x * |B x| ≤ H x)
    (hWeight : 0 < w root)
    (hMargin : root + ((4 * C + 1) / (k * d)) / r ^ 2 ≤ u)
    (hWeightComparison :
      w root ≤ 2 * w (root + ((4 * C + 1) / (k * d)) / r ^ 2)) :
    let K := (4 * C + 1) / (k * d)
    let x := root + K / r ^ 2
    root < x ∧ x ∈ Icc l u ∧ x - root = K / r ^ 2 ∧ 2 * H root ≤ H x := by
  have hx : root + ((4 * C + 1) / (k * d)) / r ^ 2 ∈ Icc l u :=
    ⟨hRoot.1.trans (le_add_of_nonneg_right (by positivity)),hMargin⟩
  exact logCrossing_doubling_at_displaced hC hk hd hr hRoot hZero hB hBd hSlope hUpper
    (hLower _ hx) hWeight hMargin hWeightComparison

end MolecularGround.Fractional.ReciprocalCrossing
