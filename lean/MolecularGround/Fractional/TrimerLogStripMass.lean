module

public import MolecularGround.Fractional.TrimerCrossingAnnuli
public import MolecularGround.Fractional.TrimerReciprocalCutoff

/-! The width of the projected strip controls cutoff mass on the fixed
angular rectangle and an expanding radial annulus. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The cutoff occupies at most a length `2η/d` on each transverse
slice, using only the root at that fixed radius and latitude. -/
theorem transverseLogStripMass {B f : ℝ → ℝ} {l u root d η : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hRoot : root ∈ Icc l u) (hZero : B root = 0)
    (hB : ContinuousOn B (Icc l u)) (hBd : DifferentiableOn ℝ B (interior (Icc l u)))
    (hSlope : ∀ x ∈ interior (Icc l u), d ≤ deriv B x)
    (hF : ContinuousOn f (Icc l u)) (hFB : ∀ x ∈ Icc l u, f x ∈ Icc (0 : ℝ) 1)
    (hStrip : ∀ x ∈ Icc l u, η ≤ |B x| → f x = 0) :
    (∫ x in l..u, f x ^ 2) ≤ 2 * η / d := by
  have hlu := hRoot.1.trans hRoot.2
  let J := Icc (root - η / d) (root + η / d)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hIJ : Integrable (J.indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrable_indicator_iff hJ).2 (integrableOn_const isCompact_Icc.measure_ne_top)
  have hF' : IntervalIntegrable (fun x => f x ^ 2) volume l u := by
    change IntervalIntegrable (f ^ 2) volume l u
    exact ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hlu] using hF.pow 2)
  have he (x : ℝ) (hx : x ∈ Icc l u) :
      f x ^ 2 ≤ J.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hxJ : x ∈ J
    · rw [indicator_of_mem hxJ]
      nlinarith [(hFB x hx).1, (hFB x hx).2, mul_nonneg (hFB x hx).1 (sub_nonneg.mpr (hFB x hx).2)]
    · rw [indicator_of_notMem hxJ]
      have hdist : η / d < |x - root| := by
        apply lt_of_not_ge
        intro h
        obtain ⟨ha, hb⟩ := abs_le.mp h
        exact hxJ ⟨by linarith, by linarith⟩
      have hBabs := abs_channel_ge hRoot hZero hB hBd hSlope x hx
      have hηB : η ≤ |B x| := by
        have h := ((div_lt_iff₀ hd).1 hdist).le
        exact (by simpa only [mul_comm] using h : η ≤ d * |x - root|).trans hBabs
      simp [hStrip x hx hηB]
  calc
    _ ≤ ∫ x in l..u, J.indicator (fun _ => (1 : ℝ)) x :=
      intervalIntegral.integral_mono_on hlu hF' hIJ.intervalIntegrable he
    _ ≤ ∫ x, J.indicator (fun _ => (1 : ℝ)) x := by
      rw [intervalIntegral.integral_of_le hlu]
      exact setIntegral_le_integral hIJ (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    _ = _ := by
      rw [integral_indicator hJ, setIntegral_const, smul_eq_mul, mul_one]
      change (volume (Icc (root - η / d) (root + η / d))).toReal = _
      have hn : 0 ≤ root + η / d - (root - η / d) := by
        have h := div_nonneg hη.le hd.le
        linarith
      rw [Real.volume_Icc, ENNReal.toReal_ofReal hn]
      ring

private theorem logMass_slicePair_continuous (r : ℝ) :
    Continuous (fun z : ℝ × ℝ => chartPoint r z.2 z.1) := by
  unfold chartPoint
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_snd
  · exact continuous_fst

private theorem logMass_slice_continuous (r ζ : ℝ) :
    Continuous (fun ξ => chartPoint r ξ ζ) :=
  (logMass_slicePair_continuous r).comp (continuous_const.prodMk continuous_id)

private theorem logMass_latitude_integrable {b : R3 → ℝ} (hb : Continuous b)
    {r l u z₀ z₁ : ℝ} (hx : l ≤ u) (hz : z₀ ≤ z₁) :
    IntervalIntegrable (fun ζ => ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) volume z₀ z₁ := by
  let P (z : ℝ × ℝ) := b (chartPoint r z.2 z.1) ^ 2
  have hP : Continuous P := (hb.comp (logMass_slicePair_continuous r)).pow 2
  have hI : IntegrableOn P (Icc z₀ z₁ ×ˢ Icc l u) :=
    hP.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
  have h := hI.integral_prod_left
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hz).2
  change Integrable (fun ζ => ∫ ξ in l..u, P (ζ, ξ)) (volume.restrict (Icc z₀ z₁))
  simp_rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc]
  exact h

/-- The width estimate integrates with the exact `r²` chart Jacobian.
No measurable selection of transverse roots is needed. -/
theorem annularLogStripMass {D s₀ R l u z₀ z₁ d η : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    (hR : 0 < R) (hx : l ≤ u) (hz : z₀ ≤ z₁) (hd : 0 < d) (hη : 0 < η)
    {Ω : Set R3} {B χ : R3 → ℝ}
    (hB : ContinuousOn B Ω) (hχ : IsTest χ) (hχB : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχStrip : ∀ x, η ≤ |B x| → χ x = 0)
    (hBox : let U := chartBox (Icc (R / 2) (3 * R)) (Icc z₀ z₁) (Icc l u)
      U ⊆ chartSource D ∧ (∀ p ∈ U, s₀ ≤ north D p) ∧
        crossingChart D '' U ⊆ Ω ∧ Function.support χ ⊆ crossingChart D '' U)
    (hRoots : ∀ r ∈ Icc (R / 2) (3 * R), ∀ ζ ∈ Icc z₀ z₁,
      let b := fun ξ => B (crossingChart D (chartPoint r ξ ζ))
      DifferentiableOn ℝ b (interior (Icc l u)) ∧
        (∀ x ∈ interior (Icc l u), d ≤ deriv b x) ∧ ∃ root ∈ Icc l u, b root = 0) :
    mass χ ≤ (215 / 12 : ℝ) * (z₁ - z₀) / (D * s₀ * d) * η * R ^ 3 := by
  let U := chartBox (Icc (R / 2) (3 * R)) (Icc z₀ z₁) (Icc l u)
  let b := χ ∘ crossingChart D
  obtain ⟨hSrc, hNorth, hImg, hSup⟩ := hBox
  have hU : IsCompact U := chartBox_compact isCompact_Icc isCompact_Icc isCompact_Icc
  have hUm := hU.measurableSet
  have hbC : Continuous b := hχ.smooth.continuous.comp (crossingChart_continuous D)
  have hNorthC : Continuous (north D) := by unfold north northSquare; fun_prop
  have hCoord : Continuous (fun p : R3 => p 0 ^ 2) := (PiLp.continuous_apply 2 _ 0).pow 2
  have hJac : ContinuousOn (fun p : R3 => p 0 ^ 2 / (D * north D p)) U :=
    hCoord.continuousOn.div (continuous_const.mul hNorthC).continuousOn
      (fun p hp => mul_ne_zero hD.ne' (north_pos (hSrc hp)).ne')
  have hIntL : IntegrableOn (fun p => p 0 ^ 2 / (D * north D p) * b p ^ 2) U :=
    (hJac.mul (hbC.pow 2).continuousOn).integrableOn_compact hU
  have hIntR : IntegrableOn (fun p => p 0 ^ 2 * b p ^ 2) U :=
    (hCoord.mul (hbC.pow 2)).continuousOn.integrableOn_compact hU
  have hC := crossingMass_comparison hD hs₀ hUm hSrc hNorth hSup hIntL hIntR (fun _ _ => le_rfl)
  have hRad : R / 2 ≤ 3 * R := by linarith
  have hAngular (r : ℝ) (hr : r ∈ Icc (R / 2) (3 * R)) :
      (∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) ≤ (z₁ - z₀) * (2 * η / d) := by
    have hI : IntervalIntegrable (fun ζ => ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) volume z₀ z₁ :=
      logMass_latitude_integrable hbC hx hz
    have hbd := intervalIntegral.integral_mono_on hz hI intervalIntegrable_const fun ζ hζ => by
      obtain ⟨hdiff, hslope, root, hroot, hzero⟩ := hRoots r hr ζ hζ
      have hMap : Continuous (fun ξ => chartPoint r ξ ζ) := logMass_slice_continuous r ζ
      have hImg' : MapsTo (fun ξ => crossingChart D (chartPoint r ξ ζ)) (Icc l u) Ω :=
        fun ξ hξ => hImg (mem_image_of_mem _ (chartPoint_mem_box.mpr ⟨hr, hζ, hξ⟩))
      exact transverseLogStripMass hd hη hroot hzero
        (hB.comp ((crossingChart_continuous D).comp hMap).continuousOn hImg') hdiff hslope
        (hbC.comp hMap).continuousOn (fun ξ _ => hχB _) (fun ξ _ h => hχStrip _ h)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hbd
  rw [chartBox_integral_intervals hRad hx hz hIntR] at hC
  have hI := chartBox_intervalProfile_integrable hRad hx hz hIntR
  have hFac (r : ℝ) :
      (∫ ζ in z₀..z₁, ∫ ξ in l..u, (chartPoint r ξ ζ) 0 ^ 2 * b (chartPoint r ξ ζ) ^ 2) =
        r ^ 2 * (∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) := by
    change (∫ ζ in z₀..z₁, ∫ ξ in l..u, r ^ 2 * b (chartPoint r ξ ζ) ^ 2) = _
    simp_rw [intervalIntegral.integral_const_mul]
  simp_rw [hFac] at hC hI
  have hM := intervalIntegral.integral_mono_on hRad hI
    (show IntervalIntegrable (fun r : ℝ => r ^ 2 * ((z₁ - z₀) * (2 * η / d))) volume (R / 2) (3 * R)
      from ((continuous_id.pow 2).mul continuous_const).intervalIntegrable _ _)
    (fun r hr => mul_le_mul_of_nonneg_left (hAngular r hr) (sq_nonneg r))
  have hInt :
      (∫ r : ℝ in R / 2..3 * R, r ^ 2 * ((z₁ - z₀) * (2 * η / d))) =
        (215 / 12 : ℝ) * (z₁ - z₀) * η / d * R ^ 3 := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    ring
  rw [hInt] at hM
  exact hC.trans ((mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by ring))

end MolecularGround.Fractional.ReciprocalCrossing
