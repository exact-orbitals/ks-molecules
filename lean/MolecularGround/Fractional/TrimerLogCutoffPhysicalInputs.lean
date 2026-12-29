module

public import MolecularGround.Fractional.TrimerLogCrossingEndpoints

/-! At each radius and latitude, the projected slopes and the carrier
comparison produce the exact short interval for the strip cutoff. -/

open Set
open scoped Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- On a fixed angular slice the physical carrier weight is constant.
The upper slope controls the strip throughout the doubling interval. -/
theorem logCrossing_slice_data_at_displaced {C k d L r l u root w : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k) (hd : 0 < d) (hL : 0 ≤ L) (hr : 0 < r) (hw : 0 < w)
    {B H : ℝ → ℝ} (hRoot : root ∈ Icc l u) (hZero : B root = 0)
    (hB : ContinuousOn B (Icc l u)) (hBd : DifferentiableOn ℝ B (interior (Icc l u)))
    (hSlope : ∀ x ∈ interior (Icc l u), d ≤ deriv B x ∧ deriv B x ≤ L)
    (hUpper : H root ≤ C * (w / r ^ 2))
    (hLower : let x := root + ((4 * C + 1) / (k * d)) / r ^ 2
      k * w * |B x| ≤ H x)
    (hMargin : root + ((4 * C + 1) / (k * d)) / r ^ 2 ≤ u) :
    let K := (4 * C + 1) / (k * d)
    let x := root + K / r ^ 2
    root < x ∧ x ∈ Icc l u ∧ x - root = K / r ^ 2 ∧ 2 * H root ≤ H x ∧
      ∀ y ∈ Icc root x, |B y| ≤ (L * K) / r ^ 2 := by
  let K := (4 * C + 1) / (k * d)
  let x := root + K / r ^ 2
  obtain ⟨ha, hx, hDist, hDouble⟩ := logCrossing_doubling_at_displaced hC hk hd hr
    (w := fun _ => w) hRoot hZero hB hBd (fun y hy => (hSlope y hy).1)
    hUpper hLower hw hMargin (by linarith)
  refine ⟨ha, hx, hDist, hDouble, fun y hy => ?_⟩
  have hy' : y ∈ Icc l u := ⟨hRoot.1.trans hy.1, hy.2.trans hx.2⟩
  have hLo := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hB hBd
    (fun z hz => (hSlope z hz).1) root hRoot y hy' hy.1
  have hHi := (convex_Icc l u).image_sub_le_mul_sub_of_deriv_le hB hBd
    (fun z hz => (hSlope z hz).2) root hRoot y hy' hy.1
  rw [hZero, sub_zero] at hLo hHi
  rw [abs_of_nonneg ((mul_nonneg hd.le (sub_nonneg.mpr hy.1)).trans hLo)]
  calc
    _ ≤ L * (y - root) := hHi
    _ ≤ L * (x - root) := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 _) hL
    _ = _ := by rw [hDist]; ring

/-- The full-interval version follows from the lower bound at the single displaced point. -/
theorem logCrossing_slice_data_of_radialWeight {C k d L r l u root w : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k) (hd : 0 < d) (hL : 0 ≤ L) (hr : 0 < r) (hw : 0 < w)
    {B H : ℝ → ℝ} (hRoot : root ∈ Icc l u) (hZero : B root = 0)
    (hB : ContinuousOn B (Icc l u)) (hBd : DifferentiableOn ℝ B (interior (Icc l u)))
    (hSlope : ∀ x ∈ interior (Icc l u), d ≤ deriv B x ∧ deriv B x ≤ L)
    (hUpper : H root ≤ C * (w / r ^ 2))
    (hLower : ∀ x ∈ Icc l u, k * w * |B x| ≤ H x)
    (hMargin : root + ((4 * C + 1) / (k * d)) / r ^ 2 ≤ u) :
    let K := (4 * C + 1) / (k * d)
    let x := root + K / r ^ 2
    root < x ∧ x ∈ Icc l u ∧ x - root = K / r ^ 2 ∧ 2 * H root ≤ H x ∧
      ∀ y ∈ Icc root x, |B y| ≤ (L * K) / r ^ 2 := by
  have hx : root + ((4 * C + 1) / (k * d)) / r ^ 2 ∈ Icc l u :=
    ⟨hRoot.1.trans (le_add_of_nonneg_right (by positivity)),hMargin⟩
  exact logCrossing_slice_data_at_displaced hC hk hd hL hr hw hRoot hZero hB hBd hSlope
    hUpper (hLower _ hx) hMargin

end MolecularGround.Fractional.ReciprocalCrossing
