module

public import MolecularGround.Fractional.TrimerCrossingAnnuli

/-! The logarithmic energy lower bound on each short transverse crossing. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A positive carrier that doubles on an angular interval of width at
most `K / r²` forces the corresponding logarithmic energy. The cutoff
need equal one only on the short interval. -/
theorem angularLogEnergy_of_doubling {r l u z₀ z₁ K : ℝ}
    (hr : 0 < r) (hz : z₀ ≤ z₁) (hK : 0 < K) {H χ : R3 → ℝ}
    (hI : IntervalIntegrable
      (fun ζ => ∫ ξ in l..u, (χ (chartPoint r ξ ζ) *
        (partialDeriv 1 H (chartPoint r ξ ζ) / H (chartPoint r ξ ζ))) ^ 2) volume z₀ z₁)
    (hSlice : ∀ ζ ∈ Icc z₀ z₁, ∃ l' u' : ℝ,
      l ≤ l' ∧ l' < u' ∧ u' ≤ u ∧
      2 * H (chartPoint r l' ζ) ≤ H (chartPoint r u' ζ) ∧ u' - l' ≤ K / r ^ 2 ∧
      (∀ ξ ∈ Icc l' u', 0 < H (chartPoint r ξ ζ) ∧
        DifferentiableAt ℝ H (chartPoint r ξ ζ) ∧ χ (chartPoint r ξ ζ) = 1) ∧
      ContinuousOn (fun ξ => χ (chartPoint r ξ ζ) *
        (partialDeriv 1 H (chartPoint r ξ ζ) / H (chartPoint r ξ ζ))) (Icc l u)) :
    (z₁ - z₀) * (((Real.log 2) ^ 2) / K) * r ^ 2 ≤
      ∫ ζ in z₀..z₁, ∫ ξ in l..u, (χ (chartPoint r ξ ζ) *
        (partialDeriv 1 H (chartPoint r ξ ζ) / H (chartPoint r ξ ζ))) ^ 2 := by
  apply latitudeEnergy hz hI
  intro ζ hζ
  obtain ⟨a, b, ha, hab, hb, hdouble, hwidth, hPatch, hCont⟩ := hSlice ζ hζ
  let f (ξ : ℝ) := -Real.log (H (chartPoint r ξ ζ))
  let g (ξ : ℝ) := -(χ (chartPoint r ξ ζ) *
    (partialDeriv 1 H (chartPoint r ξ ζ) / H (chartPoint r ξ ζ)))
  have hSub := Icc_subset_Icc ha hb
  have hDer (ξ : ℝ) (hξ : ξ ∈ Icc a b) : HasDerivAt f (g ξ) ξ := by
    obtain ⟨hpos, hd, hχ⟩ := hPatch ξ hξ
    have hh := (hasDerivAt_chartSlice hd).log hpos.ne'
    simpa only [f, g, hχ, one_mul] using hh.fun_neg
  have hPos0 := (hPatch a ⟨le_rfl, hab.le⟩).1
  have hPos1 := (hPatch b ⟨hab.le, le_rfl⟩).1
  have hRatio : 2 ≤ H (chartPoint r b ζ) / H (chartPoint r a ζ) :=
    (le_div_iff₀ hPos0).2 hdouble
  have hDrop : Real.log 2 ≤ f a - f b := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hRatio
    rw [Real.log_div hPos1.ne' hPos0.ne'] at h
    dsimp [f]
    linarith
  have hE := transverseEnergy hab (Real.log_nonneg (by norm_num)) hr hK hDer
    (hCont.neg.mono hSub) hDrop hwidth
  have hI' : IntervalIntegrable (fun ξ => g ξ ^ 2) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (ha.trans (hab.le.trans hb))]
    exact hCont.neg.pow 2
  simpa only [g, neg_sq] using hE.trans
    (intervalIntegral.integral_mono_interval ha hab.le hb (ae_of_all _ fun _ => sq_nonneg _) hI')

/-- The square of the weighted spatial logarithmic gradient. -/
def crossingLogDensity (H χ : R3 → ℝ) (x : R3) : ℝ :=
  ∑ i, (χ x * (partialDeriv i H x / H x)) ^ 2

/-- The corresponding transverse gradient in chart coordinates. -/
def crossingLogSlice (D : ℝ) (H χ : R3 → ℝ) (p : R3) : ℝ :=
  χ (crossingChart D p) * (partialDeriv 1 (H ∘ crossingChart D) p / H (crossingChart D p))

private theorem partialDeriv_log_at {H : R3 → ℝ} {x : R3}
    (hD : DifferentiableAt ℝ H x) (h0 : H x ≠ 0) (i : Fin 3) :
    partialDeriv i (Real.log ∘ H) x = partialDeriv i H x / H x := by
  have hh := (hD.hasFDerivAt.log h0).fderiv
  change fderiv ℝ (Real.log ∘ H) x = _ at hh
  unfold partialDeriv
  rw [hh]
  simp [div_eq_mul_inv, mul_comm]

/-- The chart metric converts a transverse logarithmic lower bound into
the spatial logarithmic energy with exactly the north-coordinate factor.
The cutoff stays inside the weighted density on both sides. -/
theorem crossingLogEnergy_comparison {D s₀ : ℝ} (hD : 0 < D)
    {U : Set R3} (hU : MeasurableSet U) (hS : U ⊆ chartSource D)
    (hN : ∀ p ∈ U, s₀ ≤ north D p) {H χ : R3 → ℝ}
    (hDiff : ∀ p ∈ U, DifferentiableAt ℝ H (crossingChart D p))
    (hPos : ∀ p ∈ U, H (crossingChart D p) ≠ 0)
    (hInt : Integrable (crossingLogDensity H χ))
    (hL : IntegrableOn (fun p => crossingLogSlice D H χ p ^ 2) U)
    (hR : IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) *
      crossingLogDensity H χ (crossingChart D p)) U) :
    (s₀ / D) * (∫ p in U, crossingLogSlice D H χ p ^ 2) ≤ ∫ x, crossingLogDensity H χ x := by
  calc
    _ ≤ ∫ p in U, (p 0 ^ 2 / (D * north D p)) * crossingLogDensity H χ (crossingChart D p) := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (hL.const_mul _) hR hU
      intro p hp
      have hder : DifferentiableAt ℝ (H ∘ crossingChart D) p :=
        (hDiff p hp).comp p (crossingChart_differentiableAt (hS hp))
      have h := transverse_metric_cancel hD (hS hp)
        ((hDiff p hp).log (hPos p hp) : DifferentiableAt ℝ (Real.log ∘ H) (crossingChart D p))
      rw [det_crossingChart hD (hS hp)] at h
      change (north D p / D) * partialDeriv 1 (Real.log ∘ (H ∘ crossingChart D)) p ^ 2 ≤
        (p 0 ^ 2 / (D * north D p)) * ∑ i, (partialDeriv i (Real.log ∘ H) (crossingChart D p)) ^ 2 at h
      rw [partialDeriv_log_at hder (hPos p hp)] at h
      simp_rw [partialDeriv_log_at (hDiff p hp) (hPos p hp)] at h
      have hm := mul_le_mul_of_nonneg_left h (sq_nonneg (χ (crossingChart D p)))
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hN p hp) hD.le) (sq_nonneg _)).trans ?_
      unfold crossingLogDensity crossingLogSlice
      simpa only [mul_pow, ← Finset.mul_sum, mul_left_comm, Function.comp_apply] using hm
    _ = ∫ x in crossingChart D '' U, crossingLogDensity H χ x :=
      (crossingChart_integral hD hU hS (crossingLogDensity H χ)).symm
    _ ≤ _ := setIntegral_le_integral hInt (ae_of_all _ fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A quadratic slice lower bound on the fixed angular rectangle gives
cubic logarithmic energy on an expanding annulus. -/
theorem annularLogEnergy_onChart {D s₀ R l u z₀ z₁ c : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    (hR : 0 < R) (hx : l ≤ u) (hz : z₀ ≤ z₁) (hc : 0 ≤ c) {H χ : R3 → ℝ}
    (hInt : Integrable (crossingLogDensity H χ))
    (hBox : let U := chartBox (Icc R (2 * R)) (Icc z₀ z₁) (Icc l u)
     U ⊆ chartSource D ∧ (∀ p ∈ U, s₀ ≤ north D p) ∧
     (∀ p ∈ U, DifferentiableAt ℝ H (crossingChart D p) ∧ H (crossingChart D p) ≠ 0) ∧
     IntegrableOn (fun p => crossingLogSlice D H χ p ^ 2) U ∧
     IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) * crossingLogDensity H χ (crossingChart D p)) U) :
    (∀ r ∈ Icc R (2 * R),
      c * r ^ 2 ≤ ∫ ζ in z₀..z₁, ∫ ξ in l..u, crossingLogSlice D H χ (chartPoint r ξ ζ) ^ 2) →
    (s₀ / D) * c * R ^ 3 ≤ ∫ x, crossingLogDensity H χ x := by
  intro hAngular
  obtain ⟨hSrc, hNorth, hRegular, hIntL, hIntR⟩ := hBox
  have hr : R ≤ 2 * R := by linarith
  apply annularEnergy hR (div_nonneg hs₀.le hD.le) hc
    (chartBox_intervalProfile_integrable hr hx hz hIntL) hAngular
  have he := crossingLogEnergy_comparison hD
    (chartBox_measurable measurableSet_Icc measurableSet_Icc measurableSet_Icc) hSrc hNorth
    (fun p hp => (hRegular p hp).1) (fun p hp => (hRegular p hp).2) hInt hIntL hIntR
  rwa [chartBox_integral_intervals hr hx hz hIntL] at he

/-- At every radius in the annulus and latitude in the fixed rectangle,
a carrier doubling on a short interval where the cutoff is one yields
the same cubic lower constant. -/
theorem annularLogEnergy_of_doubling {D s₀ R l u z₀ z₁ K : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    (hR : 0 < R) (hx : l ≤ u) (hz : z₀ ≤ z₁) (hK : 0 < K) {H χ : R3 → ℝ}
    (hInt : Integrable (crossingLogDensity H χ))
    (hBox : let U := chartBox (Icc R (2 * R)) (Icc z₀ z₁) (Icc l u)
     U ⊆ chartSource D ∧ (∀ p ∈ U, s₀ ≤ north D p) ∧
     (∀ p ∈ U, DifferentiableAt ℝ H (crossingChart D p) ∧ H (crossingChart D p) ≠ 0) ∧
     IntegrableOn (fun p => crossingLogSlice D H χ p ^ 2) U ∧
     IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) * crossingLogDensity H χ (crossingChart D p)) U)
    (hI : ∀ r ∈ Icc R (2 * R), IntervalIntegrable
      (fun ζ => ∫ ξ in l..u, crossingLogSlice D H χ (chartPoint r ξ ζ) ^ 2) volume z₀ z₁)
    (hSlice : ∀ r ∈ Icc R (2 * R), ∀ ζ ∈ Icc z₀ z₁, ∃ l' u' : ℝ,
      l ≤ l' ∧ l' < u' ∧ u' ≤ u ∧
      2 * H (crossingChart D (chartPoint r l' ζ)) ≤ H (crossingChart D (chartPoint r u' ζ)) ∧
      u' - l' ≤ K / r ^ 2 ∧
      (∀ ξ ∈ Icc l' u', 0 < H (crossingChart D (chartPoint r ξ ζ)) ∧
        χ (crossingChart D (chartPoint r ξ ζ)) = 1) ∧
      ContinuousOn (fun ξ => crossingLogSlice D H χ (chartPoint r ξ ζ)) (Icc l u)) :
    (s₀ / D) * ((z₁ - z₀) * ((Real.log 2) ^ 2 / K)) * R ^ 3 ≤ ∫ x, crossingLogDensity H χ x := by
  refine annularLogEnergy_onChart hD hs₀ hR hx hz (by positivity) hInt hBox fun r hr => ?_
  have hRr : 0 < r := hR.trans_le hr.1
  refine angularLogEnergy_of_doubling hRr hz hK (H := H ∘ crossingChart D)
    (χ := χ ∘ crossingChart D) (hI r hr) fun ζ hζ => ?_
  obtain ⟨a, b, ha, hab, hb, hDouble, hWidth, hLocal, hCont⟩ := hSlice r hr ζ hζ
  refine ⟨a, b, ha, hab, hb, hDouble, hWidth, fun ξ hξ => ?_, hCont⟩
  have hp := chartPoint_mem_box.2 ⟨hr, hζ, Icc_subset_Icc ha hb hξ⟩
  have hChart := crossingChart_differentiableAt (hBox.1 hp)
  exact ⟨(hLocal ξ hξ).1, ((hBox.2.2.1 _ hp).1).comp _ hChart, (hLocal ξ hξ).2⟩

end MolecularGround.Fractional.ReciprocalCrossing
