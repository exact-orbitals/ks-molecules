module

public import MolecularGround.Fractional.TrimerPhysicalSignedSlices

/-! Uniform reflected cap coverage in the bounded upper angular
coordinates of the physical crossing. -/

open Filter Set Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Exterior radial region restricted to a bounded angular cap. -/
def signedExteriorCap (D R L : ℝ) (v : R3) : Set R3 :=
  {x | R < ‖x‖ ∧ D * ‖exteriorDirection D x - v‖ < L}

theorem signedExteriorCap_isOpen {D R L : ℝ} (hD : D ≠ 0) (v : R3) :
    IsOpen (signedExteriorCap D R L v) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt (continuous_const.mul ((exteriorDirection_continuous hD).sub continuous_const).norm)
      continuous_const)

/-- Two nearby slice rays have their complete reflected half-shell
inside a uniformly enlarged angular cap. -/
theorem signedExteriorCap_reflectedShell {D R L δ : ℝ}
    (hD : 0 < D) (hR : R < D ^ 2) (hδ : 0 < δ)
    {a b v : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hsum : a + b ≠ 0)
    (hNear : D * ‖a - b‖ ≤ 1) (hv : D * ‖a - v‖ ≤ L) :
    carrierHalfShell D δ (‖a - b‖⁻¹ • (a - b)) (‖a + b‖⁻¹ • (a + b)) ⊆
      signedExteriorCap D R (L + 3) v ∩
        (angularBisectorReflection a b) ⁻¹' signedExteriorCap D R (L + 3) v := by
  let n : R3 := ‖a - b‖⁻¹ • (a - b)
  let m : R3 := ‖a + b‖⁻¹ • (a + b)
  let T := angularBisectorReflection a b
  obtain ⟨_, hm, _, _, hq⟩ := chordMidpoint_bounds hD ha hb hab hsum
  have hm' : ‖m‖ = 1 := hm
  have hqa : (D * ‖a - m‖) ^ 2 = 2 * D ^ 2 * (1 - ⟪m, a⟫_ℝ) := by
    rw [mul_pow, norm_sub_sq_real, ha, hm', real_inner_comm a m]
    ring
  have ham : D * ‖a - m‖ ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [hqa, one_pow]
    have hsq := pow_le_pow_left₀ (mul_nonneg hD.le (norm_nonneg (a - b))) hNear 2
    exact hq.trans (by nlinarith only [hsq])
  have hTm : T m = m := by
    have hSwap := angularBisector_swaps (ha.trans hb.symm)
    change (angularBisectorReflection a b) (‖a + b‖⁻¹ • (a + b)) = _
    rw [map_smul, map_add, hSwap.1, hSwap.2, add_comm b a]
  intro x hx
  let u := exteriorDirection D x
  have hu : ‖u‖ = 1 := (carrierHalfShell_radial hD.ne' hδ hx).2.1
  have hqU : (D * ‖u - m‖) ^ 2 = exteriorChordSquared D m x := by
    rw [mul_pow, norm_sub_sq_real, hu, hm', real_inner_comm m u]
    change _ = 2 * D ^ 2 * (1 - ⟪m, u⟫_ℝ)
    ring
  have hU : D * ‖u - m‖ ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [hqU, one_pow]
    exact hx.2.2.2
  have hTriangle (z : R3) (hz : D * ‖z - m‖ ≤ 1) : D * ‖z - v‖ < L + 3 := by
    have h1 : D * ‖z - v‖ ≤ D * ‖z - m‖ + D * ‖m - v‖ := by
      have hs : ‖z - v‖ ≤ ‖z - m‖ + ‖m - v‖ := by simpa only [dist_eq_norm] using dist_triangle z m v
      have ht := mul_le_mul_of_nonneg_left hs hD.le
      rwa [mul_add] at ht
    have h2 : D * ‖m - v‖ ≤ D * ‖m - a‖ + D * ‖a - v‖ := by
      have hs : ‖m - v‖ ≤ ‖m - a‖ + ‖a - v‖ := by simpa only [dist_eq_norm] using dist_triangle m a v
      have ht := mul_le_mul_of_nonneg_left hs hD.le
      rwa [mul_add] at ht
    rw [norm_sub_rev m a] at h2
    linarith
  have hTx : exteriorDirection D (T x) = T u := by
    change (max (D ^ 2) ‖T x‖)⁻¹ • T x = T ((max (D ^ 2) ‖x‖)⁻¹ • x)
    rw [LinearIsometryEquiv.norm_map, map_smul]
  have hU' : D * ‖T u - m‖ ≤ 1 := by
    rw [← hTm, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hU
  have hxR : R < ‖x‖ := hR.trans_le hx.1
  refine ⟨⟨hxR, hTriangle u hU⟩, ?_⟩
  change R < ‖T x‖ ∧ D * ‖exteriorDirection D (T x) - v‖ < L + 3
  rw [LinearIsometryEquiv.norm_map, hTx]
  exact ⟨hxR, hTriangle (T u) hU'⟩

/-- The scaled chord distance from the north pole is bounded by the
ordinary transverse and latitude coordinates. -/
theorem unitAngularPoint_northCap {D ξ ζ : ℝ} (hD : 0 < D)
    (hN : 0 < north D (chartPoint 1 ξ ζ)) :
    (D * ‖unitAngularPoint D ξ ζ - EuclideanSpace.single 2 1‖) ^ 2 ≤ 2 * (ξ ^ 2 + ζ ^ 2) := by
  let a := unitAngularPoint D ξ ζ
  let e : R3 := EuclideanSpace.single 2 1
  let S := north D (chartPoint 1 ξ ζ)
  have hSrc : chartPoint 1 ξ ζ ∈ chartSource D := ⟨by norm_num [chartPoint], Real.sqrt_pos.mp hN⟩
  have ha : ‖a‖ = 1 := norm_crossingChart hD hSrc
  have he : ‖e‖ = 1 := by simp [e]
  have hS : 0 ≤ S := hN.le
  have hSD : S ≤ D := north_le_D hD hSrc
  have hSq : S ^ 2 = D ^ 2 - ξ ^ 2 - ζ ^ 2 := north_sq hSrc
  have hInner : ⟪a, e⟫_ℝ = S / D := by
    rw [EuclideanSpace.inner_single_right]
    simp [a, unitAngularPoint, chartPoint, S]
  rw [mul_pow, norm_sub_sq_real, ha, he, hInner]
  have hEq : D ^ 2 * (1 ^ 2 - 2 * (S / D) + 1 ^ 2) = 2 * (D ^ 2 - D * S) := by
    field_simp [hD.ne']
    ring
  rw [hEq]
  nlinarith [mul_nonneg hS (sub_nonneg.mpr hSD)]

/-- The small-error reflection comparison stays in a bounded angular
cap and gives a transverse derivative estimate on the actual slice. -/
theorem signedExteriorCap_slice_derivative {D κ p R M C ε r ξ ζ m s₀ L : ℝ}
    (hD : 2 ≤ D) (hR : R < D ^ 2) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2) (hε : 0 < ε)
    (hr : 2 * D ^ 2 ≤ r) (hm : |ξ| < m) (hs₀ : 0 < s₀)
    (hN : s₀ < north D (chartPoint 1 ξ ζ)) {v : R3}
    (hAx : D * ‖unitAngularPoint D ξ ζ - v‖ ≤ L)
    {E : R3 → ℝ} (hE : ContDiffOn ℝ ∞ E (signedExteriorCap D R (L + 3) v))
    (hAmp : ∀ x ∈ signedExteriorCap D R (L + 3) v, |E x| ≤ ε * M)
    (hSource : ∀ x ∈ signedExteriorCap D R (L + 3) v, |scaledCarrierGauge D κ p E x| ≤ ε * C)
    (hDiff : DifferentiableAt ℝ (fun t => E (r • unitAngularPoint D t ζ)) ξ) :
    |deriv (fun t => E (crossingChart D (chartPoint r t ζ))) ξ| ≤
      ε * (((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + m / s₀)) := by
  have hD0 : 0 < D := by linarith
  let a := unitAngularPoint D ξ ζ
  let b := fun t => unitAngularPoint D t ζ
  have hChart : Continuous (fun t => chartPoint 1 t ζ) := by
    unfold chartPoint
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  have hbC : Continuous b := (crossingChart_continuous D).comp hChart
  have hNC : Continuous (north D) := by unfold north northSquare; fun_prop
  have hSrc (t : ℝ) (h : 0 < north D (chartPoint 1 t ζ)) : chartPoint 1 t ζ ∈ chartSource D :=
    ⟨by norm_num [chartPoint], Real.sqrt_pos.mp h⟩
  have ha : ‖a‖ = 1 := norm_crossingChart hD0 (hSrc ξ (hs₀.trans hN))
  have hNear : ∀ᶠ t in 𝓝 ξ, D * ‖a - b t‖ < 1 := by
    have hc : Continuous (fun t => D * ‖a - b t‖) :=
      continuous_const.mul (continuous_const.sub hbC).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp [a, b])
  have hBnonzero : ∀ᶠ t in 𝓝 ξ, a + b t ≠ 0 := by
    have hc : Continuous (fun t => a + b t) := continuous_const.add hbC
    apply hc.continuousAt.eventually_ne
    change a + a ≠ (0 : R3)
    rw [← two_smul ℝ a]
    exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero))
  have hT₁ := continuous_abs.continuousAt.eventually_lt continuousAt_const hm
  have hT₂ := continuousAt_const.eventually_lt ((hNC.comp hChart).continuousAt) hN
  have hEq : (fun t => E (crossingChart D (chartPoint r t ζ))) =
      fun t => E (r • unitAngularPoint D t ζ) := by
    funext t
    rw [chartPoint_radial_unitAngular]
  rw [hEq]
  apply centeredCarrier_slice_derivative_bound_scaled hD hM hC hp hκ hr hm.le hs₀ hN.le hε
    (signedExteriorCap_isOpen hD0.ne' v) hE hAmp hSource hDiff
  filter_upwards [hT₁.filter_mono nhdsWithin_le_nhds, hT₂.filter_mono nhdsWithin_le_nhds,
    hNear.filter_mono nhdsWithin_le_nhds, hBnonzero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht₁ ht₂ ht₃ ht₄ ht₅
  refine ⟨ht₁.le, ht₂.le, fun δ hδ => ?_⟩
  have ht : t ≠ ξ := ht₅
  have htSrc := hSrc t (hs₀.trans ht₂)
  have hbt : ‖b t‖ = 1 := norm_crossingChart hD0 htSrc
  have hab : a ≠ b t := by
    intro he
    have hpoint := crossingChart_injOn hD0 (hSrc ξ (hs₀.trans hN)) htSrc he
    exact ht (congrArg (fun p : R3 => p 1) hpoint).symm
  exact signedExteriorCap_reflectedShell hD0 hR hδ ha hbt hab ht₄ ht₃.le hAx

end MolecularGround.Fractional.ReciprocalCrossing
