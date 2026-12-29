module

public import MolecularGround.Fractional.TrimerSignedEvenChart
public import MolecularGround.Fractional.TrimerSignedCapWeight

/-! The exterior reflected cap has a uniform site-weight bound even
where its regularized radial direction is shorter than a unit vector. -/

open Set

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A cap defined by the regularized direction gives at most twice
the same chord radius for the true unit direction. -/
theorem trueDirection_chord_le {D : ℝ} {x v : R3} (hx : 0 < ‖x‖) (hv : ‖v‖ = 1) :
    ‖‖x‖⁻¹ • x - v‖ ≤ 2 * ‖exteriorDirection D x - v‖ := by
  let r := ‖x‖
  let m := max (D ^ 2) r
  let y := exteriorDirection D x
  have hm : 0 < m := hx.trans_le (le_max_right _ _)
  have hmr : r ≤ m := le_max_right _ _
  have hy : y = m⁻¹ • x := rfl
  have he : ‖r⁻¹ • x - y‖ = 1 - ‖y‖ := by
    rw [hy,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hm.le),
      abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hx hmr)),sub_mul,inv_mul_cancel₀ hx.ne']
  have hlen : 1 - ‖y‖ ≤ ‖y - v‖ := by
    rw [← hv]
    simpa only [norm_sub_rev] using (norm_sub_norm_le v y)
  have htri : ‖r⁻¹ • x - v‖ ≤ ‖r⁻¹ • x - y‖ + ‖y - v‖ := by
    simpa only [dist_eq_norm] using dist_triangle (r⁻¹ • x) y v
  linarith

/-- The same fixed cap used by the derivative comparison has a uniformly
bounded three-site sum in the common radial gauge. -/
theorem signedEvenCap_siteSum_bound {D κ : ℝ} (hD : 11 ≤ D)
    (hκ : κ ∈ Icc (1 / 2 : ℝ) 2) {x : R3}
    (hx : x ∈ signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1)) :
    let p := κ⁻¹ - 1
    (∑ i, radialSiteWeight κ p ‖x - EquilateralTrimer.centeredVertices D i‖) /
      carrierWeight κ p ‖x‖ ≤ 3 * Real.exp (52 + Real.log 2) := by
  intro p
  let v : R3 := EuclideanSpace.single 2 1
  have hD0 : 0 < D := by linarith
  have hr : D ^ 2 / 2 < ‖x‖ := hx.1
  have hr0 : 0 < ‖x‖ := (by positivity : 0 < D ^ 2 / 2).trans hr
  have hv : ‖v‖ = 1 := by simp [v]
  have hNear : D * ‖‖x‖⁻¹ • x - v‖ ≤ 12 := by
    have H := mul_le_mul_of_nonneg_left (trueDirection_chord_le (D := D) hr0 hv) hD0.le
    nlinarith only [H,hx.2]
  have hsites (i : Fin 3) : ‖EquilateralTrimer.centeredVertices D i‖ ≤ D :=
    (sq_le_sq₀ (norm_nonneg _) hD0.le).1 (by nlinarith [(centeredVertex_geometry D i).2,sq_nonneg D])
  have hLarge : 2 * (2 * 12 + 2) ≤ ‖x‖ := by nlinarith [sq_nonneg (D - 11)]
  have hg := signedCap_sumSiteWeight_div (κ := κ) (p := p) (L := 12) hD0
    (by norm_num) hr.le hLarge (fun i => (centeredVertex_geometry D i).1) hsites hNear
  have hκ₀ : 0 ≤ κ := by linarith [hκ.1]
  have hk : |κ| ≤ 2 := by rw [abs_of_nonneg hκ₀]; exact hκ.2
  have hLog := mul_le_of_le_one_left (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))
    (signedEvenRectangle_power hκ)
  refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  linarith only [hk,hLog]

end MolecularGround.Fractional.ReciprocalCrossing
