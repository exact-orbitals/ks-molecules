module

public import MolecularGround.Fractional.TrimerNearestBarrier

open Filter

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The reviewed logarithmic correction makes the summed radial residual
positive uniformly throughout the nearest-site exterior. -/
theorem eventually_logNearestResidual {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ D : ℝ in atTop, ∀ {κ p d : ℝ} {r : ι → ℝ} (k : ι),
      r k = d → Real.log D ≤ d → (∀ i, d ≤ r i) →
      1/2 ≤ κ → -1 ≤ p → p ≤ 1 →
      ((1/8)*(1/d^2+1/D^2))*radialSiteWeight κ p d ≤
        ∑ i, nearestResidual κ p C d (2/Real.log D) (1/D^2) (r i) *
          radialSiteWeight κ p (r i) := by
  let K := (Fintype.card ι * (48*Real.exp (1/2))) * (C+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (32*K+8))]
    with D hD κ p d r k hk hd hr hκ hp₀ hp
  have hD0 : 0 < Real.log D := by linarith
  have hd0 : 0 < d := hD0.trans_le hd
  have h8 : 8 ≤ d := by linarith
  have ha : 1/d ≤ 2/Real.log D := (one_div_le_one_div_of_le hD0 hd).trans
    (div_le_div_of_nonneg_right (by norm_num) hD0.le)
  have hA : K * (2/Real.log D) ≤ 1/16 := by
    rw [show K*(2/Real.log D) = (K*2)/Real.log D by ring]
    exact (div_le_iff₀ hD0).2 (by linarith)
  have hd₁ : d+1 ≤ 2*d := by linarith
  have hdK : 32*K ≤ d := by linarith
  have hB : K * (d+1) ≤ d^2/16 := by
    nlinarith only [mul_le_mul_of_nonneg_left hd₁ hK,
      mul_le_mul_of_nonneg_right hdK hd0.le]
  have hsmall :
      (Fintype.card ι * (48*Real.exp (1/2)))*((C+1)*(2/Real.log D+1/D^2*(d+1))) ≤
        (1+1/D^2*d^2)/8 := by
    change _ ≤ _
    rw [show (Fintype.card ι * (48*Real.exp (1/2))) *
      ((C+1)*(2/Real.log D+1/D^2*(d+1))) =
        K*(2/Real.log D) + (1/D^2)*(K*(d+1)) by dsimp [K]; ring]
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1/D^2 by positivity)
    nlinarith only [hA,h,show 0 ≤ (1/D^2)*d^2 by positivity]
  exact summedNearestResidual_lower k hk hκ hp₀ hp hC h8 hr ha (by positivity) hsmall

end MolecularGround.Fractional.ReciprocalCrossing
