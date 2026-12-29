module

public import Mathlib

/-! Parameter and Young inequalities for the half-power odd barrier. -/

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The cubic positive term controls the loss at small amplitude. At
larger amplitude a fixed radial correction pays the remaining loss. -/
theorem exists_oddHalfBarrier_parameters {c Q C κ : ℝ} (hc : 0 < c)
    (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ K ≤ R ∧
      ∀ r ≥ R, ∀ z > 0,
        0 ≤ c / z ^ 3 - Q / z - C + (K * κ / 2) * z - 36 * K ^ 2 * z / r ^ 2 := by
  let y := min 1 (c / (Q + C + 1))
  have hy : 0 < y := lt_min (by norm_num) (div_pos hc (by positivity))
  have hy1 : y ≤ 1 := min_le_left _ _
  have hyc : y * (Q + C + 1) ≤ c :=
    (le_div_iff₀ (by positivity : 0 < Q + C + 1)).1 (min_le_right _ _)
  let K := 4 * (Q / y + C + 1) / (κ * y)
  let R := max K (144 * K / κ + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : 0 < R := hK.trans_le (le_max_left _ _)
  refine ⟨K,R,hK,hR,le_max_left _ _,fun r hr z hz => ?_⟩
  have hr1 : 1 ≤ r := by
    have hr' := (le_max_right K (144 * K / κ + 1)).trans hr
    linarith [div_nonneg (show 0 ≤ 144 * K by positivity) hκ.le]
  have hr0 : 0 < r := hR.trans_le hr
  have hRa : 144 * K / κ ≤ r ^ 2 := by
    have hr' := (le_max_right K (144 * K / κ + 1)).trans hr
    nlinarith [sq_nonneg (r - 1)]
  have hLoss : 36 * K ^ 2 * z / r ^ 2 ≤ (K * κ / 4) * z := by
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).2
    have H := (div_le_iff₀ hκ).1 hRa
    nlinarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ K * z by positivity)]
  suffices h : 0 ≤ c / z ^ 3 - Q / z - C + (K * κ / 4) * z by linarith
  by_cases hz' : z ≤ y
  · have hz1 := hz'.trans hy1
    have hsq : z ^ 2 ≤ z := by nlinarith [mul_le_mul_of_nonneg_left hz1 hz.le]
    have hcu : z ^ 3 ≤ z := by nlinarith [mul_le_mul_of_nonneg_left hsq hz.le,hsq]
    have hBudget : Q * z ^ 2 + C * z ^ 3 ≤ c := by
      have h1 := mul_le_mul_of_nonneg_left hsq hQ
      have h2 := mul_le_mul_of_nonneg_left hcu hC
      have h3 := mul_le_mul_of_nonneg_right hz' (show 0 ≤ Q + C + 1 by positivity)
      linarith [h1,h2,h3,hyc,hz.le]
    have hbase : Q / z + C ≤ c / z ^ 3 := by
      apply (le_div_iff₀ (pow_pos hz _)).2
      rw [show (Q / z + C) * z ^ 3 = Q * z ^ 2 + C * z ^ 3 by field_simp [hz.ne']]
      exact hBudget
    linarith [show 0 ≤ K * κ / 4 * z by positivity]
  · have hzy := le_of_not_ge hz'
    have hQ' := div_le_div_of_nonneg_left hQ hy hzy
    have hPay : Q / y + C + 1 = (K * κ / 4) * y := by
      dsimp [K]
      field_simp [hκ.ne',hy.ne']
    have hh := mul_le_mul_of_nonneg_left hzy (show 0 ≤ K * κ / 4 by positivity)
    linarith [div_nonneg hc.le (pow_nonneg hz.le 3)]

/-- The two gradient cross terms are absorbed by the positive
half-power kinetic term. -/
theorem oddHalfBarrier_young {K J r z g : ℝ}
    (_hK : 0 ≤ K) (_hJ : 0 ≤ J) (hr : 0 < r) (hz : 0 < z) :
    6 * K * g / r ^ 2 + 4 * J * g / (r * z) ≤
      g ^ 2 / (2 * z) + 36 * K ^ 2 * z / r ^ 4 + 16 * J ^ 2 / (r ^ 2 * z) := by
  have h1 : 6 * K * g / r ^ 2 ≤ g ^ 2 / (4 * z) + 36 * K ^ 2 * z / r ^ 4 := by
    have h := sq_nonneg (g - 12 * K * z / r ^ 2)
    have h' := mul_nonneg h (show 0 ≤ 1 / (4 * z) by positivity)
    have he : g ^ 2 / (4 * z) + 36 * K ^ 2 * z / r ^ 4 - 6 * K * g / r ^ 2 =
        (g - 12 * K * z / r ^ 2) ^ 2 * (1 / (4 * z)) := by
      field_simp [hr.ne',hz.ne']
      <;> ring
    linarith only [he,h']
  have h2 : 4 * J * g / (r * z) ≤ g ^ 2 / (4 * z) + 16 * J ^ 2 / (r ^ 2 * z) := by
    have h := sq_nonneg (g - 8 * J / r)
    have h' := mul_nonneg h (show 0 ≤ 1 / (4 * z) by positivity)
    have he : g ^ 2 / (4 * z) + 16 * J ^ 2 / (r ^ 2 * z) - 4 * J * g / (r * z) =
        (g - 8 * J / r) ^ 2 * (1 / (4 * z)) := by
      field_simp [hr.ne',hz.ne']
      <;> ring
    linarith only [he,h']
  linarith only [h1,h2,show g ^ 2 / (4 * z) + g ^ 2 / (4 * z) = g ^ 2 / (2 * z) by ring]

end MolecularGround.Fractional.ReciprocalCrossing
