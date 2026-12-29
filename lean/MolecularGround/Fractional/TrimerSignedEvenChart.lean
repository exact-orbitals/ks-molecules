module

public import MolecularGround.Fractional.TrimerSignedLocalCaps
public import MolecularGround.Fractional.TrimerReferenceCarrier

/-! The fixed signed even rectangle in the concrete upper polar chart. -/

open Set

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The rectangle gives the exact radius, latitude and cap bounds used
by the finite-site comparison, uniformly over the far slices. -/
theorem signedEvenRectangle_chart {D r ξ ζ : ℝ} (hD : 3 ≤ D) (hr : 2 * D ^ 2 ≤ r)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    chartPoint r ξ ζ ∈ chartSource D ∧ 4 * (3 + 1 / 6) ≤ r ∧
    |ξ| < 2 ∧ 2 < north D (chartPoint 1 ξ ζ) ∧
    D * ‖unitAngularPoint D ξ ζ - EuclideanSpace.single 2 1‖ ≤ 3 ∧
    ∀ i, |referenceProjection D (EquilateralTrimer.centeredVertices D i) ξ ζ| ≤ 3 := by
  have hD0 : 0 < D := by linarith
  have hr0 : 0 < r := by nlinarith
  have hζ0 : 0 ≤ ζ := by linarith [hζ.1]
  have hξq : ξ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hξ.1 hξ.2 2
  have hζq : ζ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hζ0 hζ.2 2
  have hNorthQ (t : ℝ) : northSquare D (chartPoint t ξ ζ) = D ^ 2 - ξ ^ 2 - ζ ^ 2 := rfl
  have hN : 2 < north D (chartPoint 1 ξ ζ) := by
    rw [north,hNorthQ]
    exact Real.lt_sqrt (by norm_num) |>.mpr (by nlinarith)
  refine ⟨?_,by nlinarith,?_ ,hN,?_,?_⟩
  · exact ⟨hr0,by rw [hNorthQ]; nlinarith⟩
  · rw [abs_of_nonneg hξ.1]
    linarith [hξ.2]
  · apply (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 3)).1
    exact (unitAngularPoint_northCap hD0 (by linarith)).trans (by nlinarith)
  · intro i
    let s := EquilateralTrimer.centeredVertices D i
    have hsq : ‖s‖ ^ 2 = D ^ 2 / 3 := (centeredVertex_geometry D i).2
    have hsize : ‖s‖ ≤ D :=
      (sq_le_sq₀ (norm_nonneg s) hD0.le).1 (by nlinarith [sq_nonneg D])
    have hcoord (j : Fin 3) : |s j| ≤ D :=
      (show |s j| ≤ ‖s‖ by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le s j)).trans hsize
    unfold referenceProjection
    rw [abs_div,abs_of_pos hD0]
    apply (div_le_iff₀ hD0).2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hξ.1,abs_of_nonneg hζ0]
    have h1 := mul_le_mul (hcoord 0) hξ.2 hξ.1 hD0.le
    have h2 := mul_le_mul (hcoord 1) hζ.2 hζ0 hD0.le
    linarith

/-- The common carrier power stays bounded over the fixed exponent interval. -/
theorem signedEvenRectangle_power {κ : ℝ} (hκ : κ ∈ Icc (1 / 2 : ℝ) 2) :
    |κ⁻¹ - 1| ≤ 1 := by
  have hk0 : 0 < κ := by linarith [hκ.1]
  have hi : κ⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hk0]
    linarith [hκ.1]
  exact abs_le.2 ⟨by linarith [inv_nonneg.mpr hk0.le],by linarith⟩

end MolecularGround.Fractional.ReciprocalCrossing
