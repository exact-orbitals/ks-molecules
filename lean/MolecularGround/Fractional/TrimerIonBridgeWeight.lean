module

public import MolecularGround.Fractional.TrimerIonSimpleBarrier
public import MolecularGround.Fractional.TrimerOrthogonalFiber
import all MolecularGround.Fractional.TrimerOrthogonalFiber

/-! Comparing the ionic barrier weight to the bridge hydrogen sum. -/

open Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem ionBridgeWeight_le_hydrogenSum {D : ℝ} (hD : 4 ≤ D)
    (g : EquilateralTrimer D) (hg : ∀ i, ‖g.position i‖ ≤ D)
    {x : R3} (hx : x ∈ middleWindow g) :
    ionBridgeWeight g x ≤ (4 * exp 416) * √(hydrogenSum g x) := by
  have hD0 : 0 < D := by linarith
  calc
    _ ≤ exp 416 * ∑ i, exp (-dist x (g.position i)) := by
      unfold ionBridgeWeight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← exp_add, dist_eq_norm_sub]
      apply exp_le_exp.mpr
      have hri := (window_dist hD hg hx i).2
      rw [dist_eq_norm_sub] at hri
      have hmul := mul_le_mul_of_nonneg_left hri (show 0 ≤ 32/D by positivity)
      have hCancel : (32/D)*(13*D) = 416 := by field_simp [hD0.ne']; norm_num
      rw [hCancel] at hmul
      calc
        _ = -(‖x - g.position i‖) + (32 / D) * ‖x - g.position i‖ := by ring
        _ ≤ _ := by linarith only [hmul]
    _ ≤ _ := by
      rw [mul_comm (4:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (Trimer.eSite_sum g x) (exp_pos _).le

end MolecularGround.Fractional.ReciprocalCrossing
