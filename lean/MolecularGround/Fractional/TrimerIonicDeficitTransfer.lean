module

public import MolecularGround.Fractional.TrimerLocalIonicMonopole
public import MolecularGround.Fractional.TrimerIonVacancyBlock

/-! Transfer of a bounded clipped spectator defect through a compact approximation. -/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.IonProductGap

theorem integrable_weighted_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b : α → ℝ} {M : ℝ} {u : α → ℂ} (hu : MemLp u 2 μ)
    (hb : AEStronglyMeasurable b μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hM : ∀ᵐ x ∂μ, b x ≤ M) :
    Integrable (fun x => b x * ‖u x‖ ^ 2) μ := by
  refine ((hu.integrable_norm_pow two_ne_zero).const_mul M).mono'
    (hb.mul (hu.aestronglyMeasurable.norm.pow 2)) ?_
  filter_upwards [h0, hM] with x hx hxM
  rw [Real.norm_of_nonneg (mul_nonneg hx (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hxM (sq_nonneg _)

theorem weighted_sq_transfer {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b : α → ℝ} {M : ℝ} {u w : α → ℂ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ)
    (hb : AEStronglyMeasurable b μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hM : ∀ᵐ x ∂μ, b x ≤ M) :
    (∫ x, b x * ‖u x‖ ^ 2 ∂μ) ≤
      2 * (∫ x, b x * ‖w x‖ ^ 2 ∂μ) + 2 * M * (∫ x, ‖u x - w x‖ ^ 2 ∂μ) := by
  have hWu := integrable_weighted_sq hu hb h0 hM
  have hWw := integrable_weighted_sq hw hb h0 hM
  have hE : Integrable (fun x => ‖u x - w x‖ ^ 2) μ :=
    (hu.sub hw).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hWw.const_mul 2) (hE.const_mul _)]
  apply integral_mono_ae hWu ((hWw.const_mul 2).add (hE.const_mul _))
  filter_upwards [h0, hM] with x hx hxM
  have htri : ‖u x‖ ≤ ‖w x‖ + ‖u x - w x‖ := by
    calc
      ‖u x‖ = ‖w x + (u x - w x)‖ := by rw [add_comm (w x), sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hsq : ‖u x‖ ^ 2 ≤ 2 * (‖w x‖ ^ 2 + ‖u x - w x‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (by nlinarith only [sq_nonneg (‖w x‖ - ‖u x - w x‖)])
  have h1 := mul_le_mul_of_nonneg_left hsq hx
  have h2 := mul_le_mul_of_nonneg_right hxM (sq_nonneg ‖u x - w x‖)
  change b x * ‖u x‖ ^ 2 ≤ 2 * (b x * ‖w x‖ ^ 2) + (2 * M) * ‖u x - w x‖ ^ 2
  linarith only [h1, h2]

end MolecularGround.Fractional.Trimer.IonProductGap
