module

public import MolecularGround.Fractional.TrimerCarrierSmallErrorSlope
public import MolecularGround.Fractional.TrimerSmoothCrossingFamily

/-! Reflected caps of the exterior signed comparison lie in the same
radial patch. The physical transverse slices inherit both derivative
bounds and strict root margins from the signed reference. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The actual radial chart slice equals the corresponding exterior
point on its fixed scaled-sphere ray. -/
theorem chartPoint_radial_unitAngular (D r ξ ζ : ℝ) :
    crossingChart D (chartPoint r ξ ζ) = r • unitAngularPoint D ξ ζ := by
  have h : radialScale r (chartPoint 1 ξ ζ) = chartPoint r ξ ζ := by
    ext i
    fin_cases i <;> simp [radialScale, chartPoint]
  rw [← h, crossingChart_radialScale]
  rfl

private theorem contDiff_chartPoint_slice (r ζ : ℝ) :
    ContDiff ℝ ∞ (fun ξ => chartPoint r ξ ζ) := by
  apply contDiff_piLp' 2
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id
  · exact contDiff_const

private theorem chartPoint_source_of_north {D r ξ ζ : ℝ} (hr : 0 < r)
    (hN : 0 < north D (chartPoint 1 ξ ζ)) : chartPoint r ξ ζ ∈ chartSource D := by
  change 0 < r ∧ 0 < northSquare D (chartPoint r ξ ζ)
  exact ⟨hr, Real.sqrt_pos.mp hN⟩

private theorem chartPoint_norm_of_north {D r ξ ζ : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hN : 0 < north D (chartPoint 1 ξ ζ)) :
    ‖crossingChart D (chartPoint r ξ ζ)‖ = r :=
  norm_crossingChart hD (chartPoint_source_of_north hr hN)

/-- If the finite radial interface is below `D²`, every reflected cap
used at this slice is contained in the same open exterior. -/
theorem exterior_smallError_slice_deriv {D κ p R M C ε r ξ ζ m s₀ : ℝ}
    (hD : 2 ≤ D) (hR : R < D ^ 2)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2)
    (hε : 0 < ε) (hr : 2 * D ^ 2 ≤ r) (hm : |ξ| < m)
    (hs₀ : 0 < s₀) (hN : s₀ < north D (chartPoint 1 ξ ζ))
    {E : R3 → ℝ} (hE : ContDiffOn ℝ ∞ E {x | R < ‖x‖})
    (hAmp : ∀ x, R < ‖x‖ → |E x| ≤ ε * M)
    (hSource : ∀ x, R < ‖x‖ → |scaledCarrierGauge D κ p E x| ≤ ε * C) :
    |deriv (fun t => E (crossingChart D (chartPoint r t ζ))) ξ| ≤
      ε * (((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + m / s₀)) := by
  let Ω : Set R3 := {x | R < ‖x‖}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hD0 : 0 < D := by linarith
  have hr0 : 0 < r := (by positivity : 0 < 2 * D ^ 2).trans_le hr
  have hIn : crossingChart D (chartPoint r ξ ζ) ∈ Ω := by
    change R < ‖crossingChart D (chartPoint r ξ ζ)‖
    rw [chartPoint_norm_of_north hD0 hr0 (hs₀.trans hN)]
    nlinarith only [hR, hr, sq_nonneg D]
  have hDchart : DifferentiableAt ℝ (fun t => crossingChart D (chartPoint r t ζ)) ξ := by
    change DifferentiableAt ℝ (crossingChart D ∘ (fun t => chartPoint r t ζ)) ξ
    exact (crossingChart_differentiableAt (chartPoint_source_of_north hr0 (hs₀.trans hN))).comp ξ
      ((contDiff_chartPoint_slice r ζ).differentiable (by simp) ξ)
  have hDiff := ((hE.contDiffAt (hΩ.mem_nhds hIn)).differentiableAt (by simp)).comp ξ hDchart
  have hEq : (fun t => E (r • unitAngularPoint D t ζ)) =
      fun t => E (crossingChart D (chartPoint r t ζ)) := by
    funext t
    rw [chartPoint_radial_unitAngular]
  have hAE : ∀ᶠ t in 𝓝[≠] ξ, |t| ≤ m ∧ s₀ ≤ north D (chartPoint 1 t ζ) := by
    have hNorth : Continuous (north D) := by unfold north northSquare; fun_prop
    have hNorthSlice := hNorth.comp (contDiff_chartPoint_slice 1 ζ).continuous
    have hm' := continuous_abs.continuousAt.eventually_lt continuousAt_const hm
    have hN' := continuousAt_const.eventually_lt hNorthSlice.continuousAt hN
    filter_upwards [hm'.filter_mono nhdsWithin_le_nhds, hN'.filter_mono nhdsWithin_le_nhds] with t ht₁ ht₂
    exact ⟨ht₁.le, ht₂.le⟩
  rw [← hEq]
  apply centeredCarrier_slice_derivative_bound_scaled hD hM hC hp hκ hr hm.le hs₀ hN.le hε
    hΩ hE (fun x hx => hAmp x hx) (fun x hx => hSource x hx) (hEq ▸ hDiff)
  filter_upwards [hAE] with t ht
  refine ⟨ht.1, ht.2, fun δ _ x hx => ?_⟩
  have hRad := hR.trans_le hx.1
  refine ⟨hRad, ?_⟩
  change R < ‖angularBisectorReflection (unitAngularPoint D ξ ζ) (unitAngularPoint D t ζ) x‖
  rwa [LinearIsometryEquiv.norm_map]

/-- The same physical signed projection has an interior root, a strict
lower slope, and an upper slope on each certified transverse slice.
The reference-side signs and finite-sphere error margin remain inputs. -/
theorem exterior_signedSlice_root_and_slopes {D κ p R M C ε r ζ m s₀ l u d L τ : ℝ}
    (hD : 2 ≤ D) (hR : R < D ^ 2)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2)
    (hε : 0 < ε) (hr : 2 * D ^ 2 ≤ r) (hs₀ : 0 < s₀) (hlu : l < u)
    {B E : R3 → ℝ} (hE : ContDiffOn ℝ ∞ E {x | R < ‖x‖})
    (hAmp : ∀ x, R < ‖x‖ → |E x| ≤ ε * M)
    (hSource : ∀ x, R < ‖x‖ → |scaledCarrierGauge D κ p E x| ≤ ε * C)
    {P : ℝ → ℝ} (hPc : ContinuousOn P (Icc l u))
    (hPd : DifferentiableOn ℝ P (interior (Icc l u)))
    (hPl : P l < -τ) (hPu : τ < P u)
    (hPSlope : ∀ ξ ∈ interior (Icc l u), d + τ ≤ deriv P ξ ∧ deriv P ξ ≤ L - τ)
    (hChart : ∀ ξ ∈ Icc l u, |ξ| < m ∧ s₀ < north D (chartPoint 1 ξ ζ))
    (hComparison : ∀ ξ ∈ Icc l u, B (crossingChart D (chartPoint r ξ ζ)) =
      P ξ + E (crossingChart D (chartPoint r ξ ζ)))
    (hSmall : ε * M ≤ τ ∧
      ε * (((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + m / s₀)) ≤ τ) :
    let b := fun ξ => B (crossingChart D (chartPoint r ξ ζ))
    ContinuousOn b (Icc l u) ∧ DifferentiableOn ℝ b (interior (Icc l u)) ∧
      (∃ root ∈ Ioo l u, b root = 0) ∧
      ∀ ξ ∈ interior (Icc l u), d ≤ deriv b ξ ∧ deriv b ξ ≤ L := by
  let b := fun ξ => B (crossingChart D (chartPoint r ξ ζ))
  let e := fun ξ => E (crossingChart D (chartPoint r ξ ζ))
  let Ω : Set R3 := {x | R < ‖x‖}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hD0 : 0 < D := by linarith
  have hr0 : 0 < r := (by positivity : 0 < 2 * D ^ 2).trans_le hr
  have hMap : MapsTo (fun ξ => crossingChart D (chartPoint r ξ ζ)) (Icc l u) Ω := by
    intro x hx
    change R < ‖crossingChart D (chartPoint r x ζ)‖
    rw [chartPoint_norm_of_north hD0 hr0 (hs₀.trans (hChart x hx).2)]
    nlinarith only [hR, hr, sq_nonneg D]
  have heC : ContinuousOn e (Icc l u) :=
    hE.continuousOn.comp
      ((crossingChart_continuous D).comp (contDiff_chartPoint_slice r ζ).continuous).continuousOn hMap
  have hBc : ContinuousOn b (Icc l u) := (hPc.add heC).congr hComparison
  have heD (ξ : ℝ) (hξ : ξ ∈ Icc l u) : DifferentiableAt ℝ e ξ := by
    have hd := (crossingChart_differentiableAt (chartPoint_source_of_north hr0 (hs₀.trans (hChart ξ hξ).2))).comp ξ
      ((contDiff_chartPoint_slice r ζ).differentiable (by simp) ξ)
    exact ((hE.contDiffAt (hΩ.mem_nhds (hMap hξ))).differentiableAt (by simp)).comp ξ hd
  have hLocal (ξ : ℝ) (hξ : ξ ∈ interior (Icc l u)) : b =ᶠ[𝓝 ξ] (fun t => P t + e t) :=
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hξ) hComparison
  have hDif (ξ : ℝ) (hξ : ξ ∈ interior (Icc l u)) :
      DifferentiableAt ℝ (fun t => P t + e t) ξ :=
    ((hPd ξ hξ).differentiableAt (isOpen_interior.mem_nhds hξ)).add (heD ξ (interior_subset hξ))
  have hDer (ξ : ℝ) (hξ : ξ ∈ interior (Icc l u)) :
      deriv b ξ = deriv P ξ + deriv e ξ := by
    rw [(hLocal ξ hξ).deriv_eq, deriv_fun_add ((hPd ξ hξ).differentiableAt (isOpen_interior.mem_nhds hξ))
      (heD ξ (interior_subset hξ))]
  have hErr (ξ : ℝ) (hξ : ξ ∈ interior (Icc l u)) : |deriv e ξ| ≤ τ :=
    (exterior_smallError_slice_deriv hD hR hM hC hp hκ hε hr (hChart ξ (interior_subset hξ)).1
      hs₀ (hChart ξ (interior_subset hξ)).2 hE hAmp hSource).trans hSmall.2
  have hLS : |b l - P l| ≤ τ := by
    change |B (crossingChart D (chartPoint r l ζ)) - P l| ≤ τ
    rw [hComparison l (left_mem_Icc.mpr hlu.le), add_sub_cancel_left]
    exact (hAmp _ (hMap (left_mem_Icc.mpr hlu.le))).trans hSmall.1
  have hUS : |b u - P u| ≤ τ := by
    change |B (crossingChart D (chartPoint r u ζ)) - P u| ≤ τ
    rw [hComparison u (right_mem_Icc.mpr hlu.le), add_sub_cancel_left]
    exact (hAmp _ (hMap (right_mem_Icc.mpr hlu.le))).trans hSmall.1
  obtain ⟨hRoot, hLower⟩ := signedRoot_of_referenceErrors hlu hBc hPl hPu hLS hUS
    (fun ξ hξ => (hPSlope ξ hξ).1) (fun ξ hξ => by rw [hDer ξ hξ, add_sub_cancel_left]; exact hErr ξ hξ)
  refine ⟨hBc, fun ξ hξ => ?_, hRoot, fun ξ hξ => ⟨hLower ξ hξ, ?_⟩⟩
  · exact ((hDif ξ hξ).congr_of_eventuallyEq (hLocal ξ hξ)).differentiableWithinAt
  · rw [hDer ξ hξ]
    linarith [(hPSlope ξ hξ).2, (abs_le.mp (hErr ξ hξ)).2]

end MolecularGround.Fractional.ReciprocalCrossing
