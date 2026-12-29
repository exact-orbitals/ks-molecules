module

public import MolecularGround.Fractional.TrimerSignedEvenRectangle

/-! A uniform endpoint margin gives a fixed inner cutoff interval
containing every slice root. -/

open Set

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

theorem crossingRoot_clearance {l u U μ a : ℝ}
    (hU : 0 ≤ U) (_hμ : 0 < μ) {B : ℝ → ℝ}
    (hB : ContinuousOn B (Icc l u)) (hBd : DifferentiableOn ℝ B (interior (Icc l u)))
    (hS : ∀ x ∈ interior (Icc l u), deriv B x ≤ U)
    (hL : B l ≤ -μ) (hR : μ ≤ B u) (ha : a ∈ Icc l u) (ha0 : B a = 0) :
    l + μ / (U + 1) ≤ a ∧ a ≤ u - μ / (U + 1) := by
  have hl : l ∈ Icc l u := ⟨le_rfl,ha.1.trans ha.2⟩
  have hu : u ∈ Icc l u := ⟨ha.1.trans ha.2,le_rfl⟩
  have hL' := (convex_Icc l u).image_sub_le_mul_sub_of_deriv_le hB hBd hS l hl a ha ha.1
  have hR' := (convex_Icc l u).image_sub_le_mul_sub_of_deriv_le hB hBd hS a ha u hu ha.2
  rw [ha0,zero_sub] at hL'
  rw [ha0,sub_zero] at hR'
  have hU1 : 0 < U + 1 := by linarith
  have hmL : μ / (U + 1) ≤ a - l := by
    apply (div_le_iff₀ hU1).2
    nlinarith only [hL,hL',ha.1]
  have hmR : μ / (U + 1) ≤ u - a := by
    apply (div_le_iff₀ hU1).2
    nlinarith only [hR,hR',ha.2]
  exact ⟨by linarith,by linarith⟩

end MolecularGround.Fractional.ReciprocalCrossing
