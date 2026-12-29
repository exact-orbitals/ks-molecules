module

public import MolecularGround.Fractional.TrimerLogCrossingSlices
public import MolecularGround.Fractional.TrimerLogGradientTest
public import MolecularGround.Fractional.TrimerSmoothCrossingFamily

/-! The compact-chart specialization of logarithmic crossing energy. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem continuous_chartSlice (r : ℝ) :
    Continuous (fun a : ℝ × ℝ => chartPoint r a.2 a.1) := by
  unfold chartPoint
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_snd
  · exact continuous_fst

private theorem logProfile_integrable {R l u z₀ z₁ : ℝ} {F : R3 → ℝ}
    (hx : l ≤ u) (hz : z₀ ≤ z₁)
    (hF : ContinuousOn F (chartBox (Icc R (2 * R)) (Icc z₀ z₁) (Icc l u)))
    {r : ℝ} (hr : r ∈ Icc R (2 * R)) :
    IntervalIntegrable (fun ζ => ∫ ξ in l..u, F (chartPoint r ξ ζ)) volume z₀ z₁ := by
  let P (z : ℝ × ℝ) := F (chartPoint r z.2 z.1)
  have hP : ContinuousOn P (Icc z₀ z₁ ×ˢ Icc l u) := by
    refine hF.comp (continuous_chartSlice r).continuousOn fun z hz' => ?_
    exact chartPoint_mem_box.mpr ⟨hr, hz'.1, hz'.2⟩
  have hI : IntegrableOn P (Icc z₀ z₁ ×ˢ Icc l u) :=
    hP.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
  have h := hI.integral_prod_left
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hz).2
  change Integrable (fun ζ => ∫ ξ in l..u, P (ζ, ξ)) (volume.restrict (Icc z₀ z₁))
  simp_rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc]
  exact h

/-- For a positive classical orbital, smoothness on the compact annular
rectangle supplies all chart integrability conditions. The geometric
hypotheses are the doubling intervals, the chart inclusion, and the
cutoff equal to one on each of those short intervals. -/
theorem annularLogEnergy_of_smooth_doubling {D s₀ R l u z₀ z₁ K : ℝ}
    (hD : 0 < D) (hs₀ : 0 < s₀) (hR : 0 < R) (hx : l ≤ u) (hz : z₀ ≤ z₁) (hK : 0 < K)
    {Ω : Set R3} (hΩ : IsOpen Ω) {H v χ : R3 → ℝ}
    (hH : ContDiffOn ℝ ∞ H Ω) (hHP : ∀ x ∈ Ω, 0 < H x)
    (hEq : ∀ x ∈ Ω, Δ H x = 2 * v x * H x)
    (hχ : IsTest χ) (hχΩ : tsupport χ ⊆ Ω)
    (hBox : let U := chartBox (Icc R (2 * R)) (Icc z₀ z₁) (Icc l u)
      U ⊆ chartSource D ∧ (∀ p ∈ U, s₀ ≤ north D p) ∧ crossingChart D '' U ⊆ Ω)
    (hSlice : ∀ r ∈ Icc R (2 * R), ∀ ζ ∈ Icc z₀ z₁, ∃ l' u' : ℝ,
      l ≤ l' ∧ l' < u' ∧ u' ≤ u ∧
      2 * H (crossingChart D (chartPoint r l' ζ)) ≤ H (crossingChart D (chartPoint r u' ζ)) ∧
      u' - l' ≤ K / r ^ 2 ∧ ∀ ξ ∈ Icc l' u', χ (crossingChart D (chartPoint r ξ ζ)) = 1) :
    (s₀ / D) * ((z₁ - z₀) * ((Real.log 2) ^ 2 / K)) * R ^ 3 ≤
      directionalEnergy (fun i x => χ x * (partialDeriv i H x / H x)) := by
  let U := chartBox (Icc R (2 * R)) (Icc z₀ z₁) (Icc l u)
  obtain ⟨hSrc, hNorth, hImg⟩ := hBox
  have hU : IsCompact U := chartBox_compact isCompact_Icc isCompact_Icc isCompact_Icc
  let V := chartSource D ∩ crossingChart D ⁻¹' Ω
  have hV : IsOpen V := (chartSource_isOpen D).inter (hΩ.preimage (crossingChart_continuous D))
  have hUV : U ⊆ V := fun p hp => ⟨hSrc hp, hImg (mem_image_of_mem _ hp)⟩
  have hHV : ContDiffOn ℝ ∞ (H ∘ crossingChart D) V :=
    hH.comp ((chart_contDiffOn D).mono inter_subset_left) inter_subset_right
  have hSliceC : ContinuousOn (crossingLogSlice D H χ) U := by
    unfold crossingLogSlice
    have hχC : ContinuousOn (χ ∘ crossingChart D) U :=
      (hχ.smooth.continuous.comp (crossingChart_continuous D)).continuousOn
    refine hχC.mul (((contDiffOn_partialDeriv hV hHV 1).continuousOn.mono hUV).div
      (hHV.continuousOn.mono hUV) (fun p hp => (hHP _ (hUV hp).2).ne'))
  have hIntL := (hSliceC.pow 2).integrableOn_compact (μ := volume) hU
  have hLogC : ContinuousOn (crossingLogDensity H χ) Ω := by
    unfold crossingLogDensity
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hχ.smooth.continuous.continuousOn.mul
      ((contDiffOn_partialDeriv hΩ hH i).continuousOn.div hH.continuousOn
        (fun x hx => (hHP x hx).ne'))).pow 2
  have hNorthC : Continuous (north D) := by unfold north northSquare; fun_prop
  have hJac : ContinuousOn (fun p : R3 => p 0 ^ 2 / (D * north D p)) U :=
    (((PiLp.continuous_apply 2 _ 0).pow 2).continuousOn).div
      (continuous_const.mul hNorthC).continuousOn
      (fun p hp => mul_ne_zero hD.ne' (north_pos (hSrc hp)).ne')
  have hIntR : IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) *
      crossingLogDensity H χ (crossingChart D p)) U :=
    (hJac.mul (hLogC.comp (crossingChart_continuous D).continuousOn
      (fun p hp => hImg (mem_image_of_mem _ hp)))).integrableOn_compact hU
  have hI : ∀ r ∈ Icc R (2 * R), IntervalIntegrable
      (fun ζ => ∫ ξ in l..u, crossingLogSlice D H χ (chartPoint r ξ ζ) ^ 2) volume z₀ z₁ :=
    fun _ hr => logProfile_integrable hx hz (hSliceC.pow 2) hr
  have hInt : Integrable (crossingLogDensity H χ) :=
    (logGradientEnergy_le_of_classical_zeroMode hΩ hH hHP hEq hχ hχΩ).1
  refine annularLogEnergy_of_doubling hD hs₀ hR hx hz hK hInt
    ⟨hSrc, hNorth, fun p hp => ?_, hIntL, hIntR⟩ hI fun r hr ζ hζ => ?_
  · have hpΩ := hImg (mem_image_of_mem _ hp)
    exact ⟨(hH.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt (by simp), (hHP _ hpΩ).ne'⟩
  · obtain ⟨a, b, ha, hab, hb, hDouble, hWidth, hOne⟩ := hSlice r hr ζ hζ
    refine ⟨a, b, ha, hab, hb, hDouble, hWidth, fun ξ hξ => ?_, ?_⟩
    · have hp := chartPoint_mem_box.mpr ⟨hr, hζ, Icc_subset_Icc ha hb hξ⟩
      exact ⟨hHP _ (hImg (mem_image_of_mem _ hp)), hOne ξ hξ⟩
    · have hAffine : Continuous (fun ξ => chartPoint r ξ ζ) :=
        (continuous_chartSlice r).comp (continuous_const.prodMk continuous_id)
      exact hSliceC.comp hAffine.continuousOn fun ξ hξ => chartPoint_mem_box.mpr ⟨hr, hζ, hξ⟩

end MolecularGround.Fractional.ReciprocalCrossing
