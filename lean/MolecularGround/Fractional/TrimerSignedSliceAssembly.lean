module

public import MolecularGround.Fractional.TrimerSignedLocalCaps
public import MolecularGround.Fractional.TrimerSignedTraceComparison

/-! The finite-sphere amplitude and source estimates imply the root and
slope fields used by the logarithmic crossing tests, on a bounded polar
chart rather than across the full sphere. -/

open Filter Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem projected_chart_contDiff (r ζ : ℝ) :
    ContDiff ℝ ∞ (fun ξ => chartPoint r ξ ζ) := by
  apply contDiff_piLp' 2
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id
  · exact contDiff_const

/-- For a uniformly small signed error on the bounded reflected cap,
the physical slice has an interior root and both transverse slope
bounds. The approximation to the chosen signed reference is kept
explicit, including its common radial factor. -/
theorem signedLocalComparison_root_and_slopes {D κ p R M C ε r ζ m s₀ L l u d U τ : ℝ}
    (hD : 2 ≤ D) (hR : R < D ^ 2) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2) (hε : 0 < ε)
    (hr : 2 * D ^ 2 ≤ r) (hs₀ : 0 < s₀) (hlu : l < u)
    {v : R3} {B E : R3 → ℝ}
    (hE : ContDiffOn ℝ ∞ E (signedExteriorCap D R (L + 3) v))
    (hAmp : ∀ x ∈ signedExteriorCap D R (L + 3) v, |E x| ≤ ε * M)
    (hSource : ∀ x ∈ signedExteriorCap D R (L + 3) v, |scaledCarrierGauge D κ p E x| ≤ ε * C)
    {P : ℝ → ℝ} (hPc : ContinuousOn P (Icc l u))
    (hPd : DifferentiableOn ℝ P (interior (Icc l u)))
    (hPl : P l < -τ) (hPu : τ < P u)
    (hPSlope : ∀ ξ ∈ interior (Icc l u), d + τ ≤ deriv P ξ ∧ deriv P ξ ≤ U - τ)
    (hChart : ∀ ξ ∈ Icc l u, |ξ| < m ∧ s₀ < north D (chartPoint 1 ξ ζ) ∧
      D * ‖unitAngularPoint D ξ ζ - v‖ ≤ L)
    (hComparison : ∀ ξ ∈ Icc l u, B (crossingChart D (chartPoint r ξ ζ)) =
      P ξ + E (crossingChart D (chartPoint r ξ ζ)))
    (hSmall : ε * M ≤ τ ∧
      ε * (((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + m / s₀)) ≤ τ) :
    let b := fun ξ => B (crossingChart D (chartPoint r ξ ζ))
    ContinuousOn b (Icc l u) ∧ DifferentiableOn ℝ b (interior (Icc l u)) ∧
      (∃ root ∈ Ioo l u, b root = 0) ∧
      ∀ ξ ∈ interior (Icc l u), d ≤ deriv b ξ ∧ deriv b ξ ≤ U := by
  let b := fun ξ => B (crossingChart D (chartPoint r ξ ζ))
  let e := fun ξ => E (crossingChart D (chartPoint r ξ ζ))
  let Ω := signedExteriorCap D R (L + 3) v
  have hD0 : 0 < D := by linarith
  have hΩ : IsOpen Ω := signedExteriorCap_isOpen hD0.ne' v
  have hr0 : 0 < r := (by positivity : 0 < 2 * D ^ 2).trans_le hr
  have hSrc (ξ : ℝ) (hξ : ξ ∈ Icc l u) : chartPoint r ξ ζ ∈ chartSource D :=
    ⟨hr0, Real.sqrt_pos.mp (hs₀.trans (hChart ξ hξ).2.1)⟩
  have hMap : MapsTo (fun ξ => crossingChart D (chartPoint r ξ ζ)) (Icc l u) Ω := by
    intro ξ hξ
    let x := crossingChart D (chartPoint r ξ ζ)
    have hxNorm : ‖x‖ = r := norm_crossingChart hD0 (hSrc ξ hξ)
    have hxR : R < ‖x‖ := by rw [hxNorm]; nlinarith only [hR, hr, sq_nonneg D]
    have hD2x : D ^ 2 ≤ ‖x‖ := by rw [hxNorm]; nlinarith only [hr, sq_nonneg D]
    have hxDir : exteriorDirection D x = unitAngularPoint D ξ ζ := by
      rw [exteriorDirection, max_eq_right hD2x, hxNorm]
      change r⁻¹ • crossingChart D (chartPoint r ξ ζ) = _
      rw [chartPoint_radial_unitAngular, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    exact ⟨hxR, by rw [hxDir]; linarith [(hChart ξ hξ).2.2]⟩
  have heC : ContinuousOn e (Icc l u) :=
    hE.continuousOn.comp
      ((crossingChart_continuous D).comp (projected_chart_contDiff r ζ).continuous).continuousOn hMap
  have heD (ξ : ℝ) (hξ : ξ ∈ Icc l u) : DifferentiableAt ℝ e ξ := by
    have hd := (crossingChart_differentiableAt (hSrc ξ hξ)).comp ξ
      ((projected_chart_contDiff r ζ).differentiable (by simp) ξ)
    exact ((hE.contDiffAt (hΩ.mem_nhds (hMap hξ))).differentiableAt (by simp)).comp ξ hd
  have hBc : ContinuousOn b (Icc l u) := (hPc.add heC).congr hComparison
  have hLocal (ξ : ℝ) (hξ : ξ ∈ interior (Icc l u)) : b =ᶠ[𝓝 ξ] (fun t => P t + e t) :=
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hξ) hComparison
  have hDer (ξ : ℝ) (hξ : ξ ∈ interior (Icc l u)) :
      deriv b ξ = deriv P ξ + deriv e ξ := by
    rw [(hLocal ξ hξ).deriv_eq, deriv_fun_add ((hPd ξ hξ).differentiableAt (isOpen_interior.mem_nhds hξ))
      (heD ξ (interior_subset hξ))]
  have hErr (ξ : ℝ) (hξ : ξ ∈ interior (Icc l u)) : |deriv e ξ| ≤ τ := by
    have hξ' := interior_subset hξ
    obtain ⟨hm, hN, hv⟩ := hChart ξ hξ'
    have hd : DifferentiableAt ℝ (fun t => E (r • unitAngularPoint D t ζ)) ξ := by
      simp_rw [← chartPoint_radial_unitAngular]
      exact heD ξ hξ'
    exact (signedExteriorCap_slice_derivative hD hR hM hC hp hκ hε hr hm hs₀ hN hv
      hE hAmp hSource hd).trans hSmall.2
  have hSide (ξ : ℝ) (hξ : ξ ∈ Icc l u) : |b ξ - P ξ| ≤ τ := by
    change |B (crossingChart D (chartPoint r ξ ζ)) - P ξ| ≤ τ
    rw [hComparison ξ hξ, add_sub_cancel_left]
    exact (hAmp _ (hMap hξ)).trans hSmall.1
  obtain ⟨hRoot, hLower⟩ := signedRoot_of_referenceErrors hlu hBc hPl hPu
    (hSide l (left_mem_Icc.mpr hlu.le)) (hSide u (right_mem_Icc.mpr hlu.le)) (fun ξ hξ => (hPSlope ξ hξ).1)
    (fun ξ hξ => by rw [hDer ξ hξ, add_sub_cancel_left]; exact hErr ξ hξ)
  refine ⟨hBc, fun ξ hξ => ?_, hRoot, fun ξ hξ => ⟨hLower ξ hξ, ?_⟩⟩
  · have hd := ((hPd ξ hξ).differentiableAt (isOpen_interior.mem_nhds hξ)).add (heD ξ (interior_subset hξ))
    exact (hd.congr_of_eventuallyEq (hLocal ξ hξ)).differentiableWithinAt
  · rw [hDer ξ hξ]
    linarith [(hPSlope ξ hξ).2, (abs_le.mp (hErr ξ hξ)).2]

/-- Converting the inverse-separation source into the common small-error
scale requires only that the scale dominate `1/D`. -/
theorem scaledSignedSource_le_smallError {D C A ε M p : ℝ}
    (hD : 1 ≤ D) (hC : 0 ≤ C) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hεD : 1 / D ≤ ε) :
    2 * C * A / D + |p * (p + 1)| * (ε * M) / D ^ 2 ≤
      ε * (2 * C * A + |p * (p + 1)| * M) := by
  have h₁ : 2 * C * A / D ≤ (2 * C * A) * ε := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hεD
      (show 0 ≤ 2 * C * A by positivity)
  have h₂ : |p * (p + 1)| * (ε * M) / D ^ 2 ≤ |p * (p + 1)| * (ε * M) :=
    div_le_self (by positivity) (by nlinarith)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end MolecularGround.Fractional.ReciprocalCrossing
