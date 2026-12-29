module

public import MolecularGround.Fractional.TrimerSignedEvenFarReference
public import MolecularGround.Fractional.TrimerSignedEvenRectangle

/-! The exact centered reference has a fixed angular root rectangle
throughout the far region. -/

open Set

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The exact radial site sum has uniform signed margins and positive
upper and lower transverse slopes for all sufficiently large separations. -/
theorem exists_signedEvenReference_farSlopes {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ D₀ τ d U : ℝ, 3 ≤ D₀ ∧ 0 < τ ∧ 0 < d ∧ 0 ≤ U ∧
      ∀ D ≥ D₀, ∀ κ ∈ Icc (1 / 2 : ℝ) 2, ∀ r ≥ 2 * D ^ 2,
      ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ a ∈ Icc a₀ 1,
      let p := κ⁻¹ - 1
      let sites := EquilateralTrimer.centeredVertices D
      let Q := fun t => ∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p
        (referenceDistance D r ζ (sites i) t) / carrierWeight κ p r
      ContinuousOn Q (Icc (0 : ℝ) 1) ∧ DifferentiableOn ℝ Q (Icc (0 : ℝ) 1) ∧
      Q 0 < -τ ∧ τ < Q 1 ∧
      ∀ ξ ∈ Icc (0 : ℝ) 1, d ≤ deriv Q ξ ∧ deriv Q ξ ≤ U := by
  by_cases hA : a₀ ≤ 1
  · let m := a₀ * Real.exp (-(1 / 6 : ℝ))
    have hm : 0 < m := by dsimp [m]; positivity
    have hm1 : m ≤ 1 := by
      have he : Real.exp (-(1 / 6 : ℝ)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by norm_num)
      exact (mul_le_mul hA he (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    obtain ⟨τ,d,U,hτ,hd,hU,hModel⟩ := exists_scaledSignedEvenReference_rectangle hm hm1
    let δ := min (τ / 2) (d / 2)
    have hδ : 0 < δ := lt_min (half_pos hτ) (half_pos hd)
    let C := 720 * Real.exp (106 : ℝ)
    let D₀ := max 3 (C / δ)
    refine ⟨D₀,τ / 2,d / 2,U + δ,le_max_left ..,half_pos hτ,half_pos hd,by positivity,?_⟩
    intro D hD κ hκ r hr ζ hζ a ha p sites Q
    have hD3 : 3 ≤ D := (le_max_left _ _).trans hD
    have hrD : D ≤ r := by nlinarith [sq_nonneg (D - 1)]
    have hr0 : 0 < r := by linarith
    have hSmall : C / r ≤ δ := by
      have hD' : C / δ ≤ D := (le_max_right _ _).trans hD
      have H := (div_le_iff₀ hδ).1 (hD'.trans hrD)
      exact (div_le_iff₀ hr0).2 (by simpa [mul_comm] using H)
    let T := Real.exp (-κ * (D ^ 2 / r) / 6)
    let P := fun t => (T * a) * signedEvenReference κ ζ t
    have hT := signedEvenReference_radialFactor hκ hr hr0
    have ha0 : 0 < a := ha₀.trans_le ha.1
    have hTa : T * a ∈ Icc m 1 := by
      refine ⟨?_,?_⟩
      · dsimp [m]
        rw [mul_comm a₀]
        exact mul_le_mul hT.1 ha.1 ha₀.le (Real.exp_pos _).le
      · simpa only [one_mul] using
          mul_le_mul hT.2 ha.2 ha0.le (zero_le_one' ℝ)
    obtain ⟨hL,hR,hSlope⟩ := hModel κ hκ ζ hζ (T * a) hTa
    have hErr (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) 1) :
        |Q ξ - P ξ| ≤ δ ∧ DifferentiableAt ℝ Q ξ ∧ |deriv Q ξ - deriv P ξ| ≤ δ := by
      have h := signedEvenReference_farError (a := a) hD3 hκ hr hξ hζ
        (by simpa only [abs_of_pos ha0] using ha.2)
      exact ⟨h.1.trans hSmall,h.2.1,h.2.2.trans hSmall⟩
    have hL' := abs_le.mp (hErr 0 (by norm_num)).1
    have hR' := abs_le.mp (hErr 1 (by norm_num)).1
    refine ⟨fun ξ hξ => (hErr ξ hξ).2.1.continuousAt.continuousWithinAt,
      fun ξ hξ => (hErr ξ hξ).2.1.differentiableWithinAt, ?_,?_,fun ξ hξ => ?_⟩
    · linarith only [hL,hL'.2,min_le_left (τ / 2) (d / 2)]
    · linarith only [hR,hR'.1,min_le_left (τ / 2) (d / 2)]
    · have hE := abs_le.mp (hErr ξ hξ).2.2
      have hS := hSlope ξ hξ
      exact ⟨by linarith only [hE.1,hS.1,min_le_right (τ / 2) (d / 2)],
        by linarith only [hE.2,hS.2]⟩
  · refine ⟨3,1,1,0,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    intro D hD κ hκ r hr ζ hζ a ha
    exact (hA (ha.1.trans ha.2)).elim

end MolecularGround.Fractional.ReciprocalCrossing
