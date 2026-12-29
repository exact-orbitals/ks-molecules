module

public import MolecularGround.Fractional.TrimerPhysicalSignedSlices

/-! The transverse crossing slope forces a physical gradient lower bound. -/

open Filter Set Topology
open scoped ContDiff InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem transverse_chart_deriv_bound {D r ξ ζ m s₀ : ℝ} (hD : 0 < D)
    (hr : 0 < r) (hm : |ξ| < m) (hs₀ : 0 < s₀)
    (hNorth : s₀ < north D (chartPoint 1 ξ ζ)) :
    let γ := fun t => crossingChart D (chartPoint r t ζ)
    DifferentiableAt ℝ γ ξ ∧ ‖deriv γ ξ‖ ≤ r * (1 + m / s₀) / D := by
  intro γ
  have hChart (a : ℝ) : ContDiff ℝ ∞ (fun t => chartPoint a t ζ) := by
    apply contDiff_piLp' 2
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
  have hn : 0 < northSquare D (chartPoint r ξ ζ) := Real.sqrt_pos.mp (hs₀.trans hNorth)
  have hγ : DifferentiableAt ℝ γ ξ := by
    change DifferentiableAt ℝ (crossingChart D ∘ (fun t => chartPoint r t ζ)) ξ
    exact (crossingChart_differentiableAt (show chartPoint r ξ ζ ∈ chartSource D from ⟨hr,hn⟩)).comp ξ
      ((hChart r).differentiable (by simp) ξ)
  refine ⟨hγ,?_⟩
  have hNorthC : Continuous (north D) := by unfold north northSquare; fun_prop
  have hNearM := continuous_abs.continuousAt.eventually_lt continuousAt_const hm
  have hNearN := continuousAt_const.eventually_lt (hNorthC.comp (hChart 1).continuous).continuousAt hNorth
  apply le_of_tendsto hγ.hasDerivAt.tendsto_slope.norm
  filter_upwards [self_mem_nhdsWithin,hNearM.filter_mono nhdsWithin_le_nhds,
    hNearN.filter_mono nhdsWithin_le_nhds] with t ht htM htN
  have hOff : t ≠ ξ := ht
  have hA : 0 < |t - ξ| := abs_pos.mpr (sub_ne_zero.mpr hOff)
  have hCh := unitAngularPoint_transverse_chord hD hs₀ htM.le hm.le htN.le hNorth.le
  have hNorm : ‖γ t - γ ξ‖ = r * ‖unitAngularPoint D t ζ - unitAngularPoint D ξ ζ‖ := by
    dsimp only [γ]
    rw [chartPoint_radial_unitAngular,chartPoint_radial_unitAngular,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
  rw [slope,norm_smul,Real.norm_eq_abs,abs_inv]
  change |t - ξ|⁻¹ * ‖γ t - γ ξ‖ ≤ _
  rw [hNorm]
  have H := mul_le_mul_of_nonneg_left hCh (show 0 ≤ r / (D * |t - ξ|) by positivity)
  convert H using 1
  · field_simp [hD.ne',hA.ne']
  · field_simp [hD.ne',hA.ne']

/-- A positive angular slope gives a reciprocal-radius lower bound for
the ordinary gradient on the same physical slice. -/
theorem crossingSlope_physicalGradient {D r ξ ζ m s₀ d : ℝ} (hD : 0 < D)
    (hr : 0 < r) (hm : |ξ| < m) (hs₀ : 0 < s₀)
    (hNorth : s₀ < north D (chartPoint 1 ξ ζ)) (hd : 0 < d)
    {B : R3 → ℝ} (hB : DifferentiableAt ℝ B (crossingChart D (chartPoint r ξ ζ)))
    (hSlope : d ≤ deriv (fun t => B (crossingChart D (chartPoint r t ζ))) ξ) :
    (d * D / (1 + m / s₀)) ^ 2 / r ^ 2 ≤
      ∑ i, partialDeriv i B (crossingChart D (chartPoint r ξ ζ)) ^ 2 := by
  let γ := fun t => crossingChart D (chartPoint r t ζ)
  let x := γ ξ
  obtain ⟨hγ,hγBound⟩ := transverse_chart_deriv_bound hD hr hm hs₀ hNorth
  have hm0 : 0 < m := (abs_nonneg ξ).trans_lt hm
  have hM : 0 < 1 + m / s₀ := by positivity
  have hDer : deriv (fun t => B (γ t)) ξ = fderiv ℝ B x (deriv γ ξ) :=
    (hB.hasFDerivAt.comp_hasDerivAt ξ hγ.hasDerivAt).deriv
  have hNorm : ‖fderiv ℝ B x‖ = ‖∇ B x‖ := by
    unfold gradient
    rw [LinearIsometryEquiv.norm_map]
  have hop : d ≤ ‖∇ B x‖ * (r * (1 + m / s₀) / D) := by
    calc
      d ≤ fderiv ℝ B x (deriv γ ξ) := hDer ▸ hSlope
      _ ≤ ‖fderiv ℝ B x (deriv γ ξ)‖ := Real.le_norm_self _
      _ ≤ ‖fderiv ℝ B x‖ * ‖deriv γ ξ‖ := (fderiv ℝ B x).le_opNorm _
      _ ≤ _ := by rw [hNorm]; exact mul_le_mul_of_nonneg_left hγBound (norm_nonneg _)
  have hLow : (d * D / (1 + m / s₀)) / r ≤ ‖∇ B x‖ := by
    apply (div_le_iff₀ hr).2
    apply (div_le_iff₀ hM).2
    have H := (le_div_iff₀ hD).1 (show d ≤ (‖∇ B x‖ * (r * (1 + m / s₀))) / D by
      simpa only [mul_div_assoc] using hop)
    exact H.trans_eq (by ring)
  rw [sum_partialDeriv_sq,← div_pow]
  exact pow_le_pow_left₀ (by positivity) hLow 2

end MolecularGround.Fractional.ReciprocalCrossing
