module

public import MolecularGround.Fractional.TrimerCarrierReflectionComparison
public import MolecularGround.Fractional.TrimerSignedAngularSlope

/-! Reflection comparison on the fixed signed carrier's actual transverse coordinate. -/

open Filter Set Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The same signed-carrier bounds propagate to a derivative bound on the
actual centered angular slice. The reflected cap coverage stays explicit. -/
theorem centeredCarrier_slice_derivative_bound {D κ p M C r ξ ζ m s₀ : ℝ}
    (hD : 2 ≤ D) (hM : 0 ≤ M) (hC : 0 ≤ C) (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2)
    (hr : 2 * D ^ 2 ≤ r) (hm : |ξ| ≤ m) (hs₀ : 0 < s₀) (hN₀ : s₀ ≤ north D (chartPoint 1 ξ ζ))
    {Ω : Set R3} (hΩ : IsOpen Ω) {E : R3 → ℝ} (hE : ContDiffOn ℝ ∞ E Ω)
    (hAmp : ∀ x ∈ Ω, |E x| ≤ M) (hSource : ∀ x ∈ Ω, |scaledCarrierGauge D κ p E x| ≤ C)
    (hDiff : DifferentiableAt ℝ (fun t => E (r • unitAngularPoint D t ζ)) ξ)
    (hCap : ∀ᶠ t in 𝓝[≠] ξ,
      let a := unitAngularPoint D ξ ζ
      let b := unitAngularPoint D t ζ
      |t| ≤ m ∧ s₀ ≤ north D (chartPoint 1 t ζ) ∧
      ∀ δ > 0, carrierHalfShell D δ (‖a - b‖⁻¹ • (a - b)) (‖a + b‖⁻¹ • (a + b)) ⊆
        Ω ∩ (angularBisectorReflection a b) ⁻¹' Ω) :
    |deriv (fun t => E (r • unitAngularPoint D t ζ)) ξ| ≤
      ((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + m / s₀) := by
  have hd : 0 < D := by linarith
  let a := unitAngularPoint D ξ ζ
  let b := fun t => unitAngularPoint D t ζ
  let L := (carrierChordSlope D κ p (2 * M) C + 4 * M) / 2
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact div_nonneg (add_nonneg (carrierChordSlope_nonneg D κ p (by positivity) hC)
      (by positivity)) (by positivity)
  have hSrc (t : ℝ) (hN : s₀ ≤ north D (chartPoint 1 t ζ)) :
      chartPoint 1 t ζ ∈ chartSource D :=
    ⟨by norm_num [chartPoint], Real.sqrt_pos.mp (hs₀.trans_le hN)⟩
  have ha : ‖a‖ = 1 := norm_crossingChart hd (hSrc ξ hN₀)
  have hb (t : ℝ) (hN : s₀ ≤ north D (chartPoint 1 t ζ)) : ‖b t‖ = 1 :=
    norm_crossingChart hd (hSrc t hN)
  have hBc : Continuous b :=
    (crossingChart_continuous D).comp (by
      unfold chartPoint
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i <;> fun_prop)
  have hClose : ∀ᶠ t in 𝓝 ξ, D * ‖a - b t‖ < 1 := by
    have hF : Continuous (fun t => D * ‖a - b t‖) :=
      continuous_const.mul (continuous_const.sub hBc).norm
    exact hF.continuousAt.eventually_lt continuousAt_const (by simp [a, b])
  have hOn : ∀ᶠ t in 𝓝[≠] ξ,
      |t| ≤ m ∧ s₀ ≤ north D (chartPoint 1 t ζ) ∧
      |E (r • unitAngularPoint D t ζ) - E (r • unitAngularPoint D ξ ζ)| ≤
        L * (D * ‖unitAngularPoint D t ζ - unitAngularPoint D ξ ζ‖) := by
    filter_upwards [hCap, self_mem_nhdsWithin, hClose.filter_mono nhdsWithin_le_nhds] with t hc ht ht'
    obtain ⟨hm', hN, hRegion⟩ := hc
    have ht₀ : t ≠ ξ := ht
    have hne : a ≠ b t := by
      intro hEq
      have hQ := crossingChart_injOn hd (hSrc ξ hN₀) (hSrc t hN) hEq
      exact ht₀ (congrArg (fun p : R3 => p 1) hQ).symm
    have hsum : a + b t ≠ 0 := by
      intro hEq
      have H := congrArg (fun p : R3 => p 2) hEq
      have hx := crossingChart_third_pos hd (hSrc ξ hN₀)
      have hy := crossingChart_third_pos hd (hSrc t hN)
      change 0 < a 2 at hx
      change 0 < b t 2 at hy
      change a 2 + b t 2 = 0 at H
      linarith
    have hBound := centeredCarrier_chordLipschitz hD hM hC hp hκ hΩ hE hAmp hSource
      ha (hb t hN) hne hsum ht'.le hr hRegion
    refine ⟨hm', hN, ?_⟩
    change |E (r • b t) - E (r • a)| ≤ L * (D * ‖b t - a‖)
    rw [abs_sub_comm, norm_sub_rev]
    exact hBound.trans_eq (by dsimp only [L]; ring)
  exact centered_signedError_transverse hd hs₀ hL hm hN₀ hDiff hOn

/-- The signed root and lower derivative for the actual centered profile,
when it is written as the chosen reference plus the same controlled error.
The cap coverage and smallness margin are the physical inputs. -/
theorem centeredCarrier_signedSlice_root_slope {D κ p M C r ζ m s₀ l u ε d : ℝ}
    (hD : 2 ≤ D) (hM : 0 ≤ M) (hC : 0 ≤ C) (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2)
    (hr : 2 * D ^ 2 ≤ r) (hs₀ : 0 < s₀) (hlu : l < u)
    {Ω : Set R3} (hΩ : IsOpen Ω) {E : R3 → ℝ} (hE : ContDiffOn ℝ ∞ E Ω)
    (hAmp : ∀ x ∈ Ω, |E x| ≤ M) (hSource : ∀ x ∈ Ω, |scaledCarrierGauge D κ p E x| ≤ C)
    {P : ℝ → ℝ} (hP : DifferentiableOn ℝ P (interior (Icc l u)))
    (hPl : P l < -ε) (hPu : ε < P u)
    (hPSlope : ∀ ξ ∈ interior (Icc l u), d + ε ≤ deriv P ξ)
    (hEndpoints : |E (r • unitAngularPoint D l ζ)| ≤ ε ∧ |E (r • unitAngularPoint D u ζ)| ≤ ε)
    (hSmall : ((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + m / s₀) ≤ ε)
    (hCont : ContinuousOn (fun ξ => P ξ + E (r • unitAngularPoint D ξ ζ)) (Icc l u))
    (hAngular : ∀ ξ ∈ interior (Icc l u),
      |ξ| ≤ m ∧ s₀ ≤ north D (chartPoint 1 ξ ζ) ∧
      DifferentiableAt ℝ (fun t => E (r • unitAngularPoint D t ζ)) ξ ∧
      ∀ᶠ t in 𝓝[≠] ξ,
        let a := unitAngularPoint D ξ ζ
        let b := unitAngularPoint D t ζ
        |t| ≤ m ∧ s₀ ≤ north D (chartPoint 1 t ζ) ∧
        ∀ δ > 0, carrierHalfShell D δ (‖a - b‖⁻¹ • (a - b)) (‖a + b‖⁻¹ • (a + b)) ⊆
          Ω ∩ (angularBisectorReflection a b) ⁻¹' Ω) :
    let B := fun ξ => P ξ + E (r • unitAngularPoint D ξ ζ)
    (∃ root ∈ Ioo l u, B root = 0) ∧ ∀ ξ ∈ interior (Icc l u), d ≤ deriv B ξ := by
  intro B
  apply signedRoot_of_referenceErrors hlu hCont hPl hPu
  · rw [add_sub_cancel_left]
    exact hEndpoints.1
  · rw [add_sub_cancel_left]
    exact hEndpoints.2
  · exact hPSlope
  · intro ξ hξ
    obtain ⟨hx, hN, hDiff, hCap⟩ := hAngular ξ hξ
    have hErr := centeredCarrier_slice_derivative_bound hD hM hC hp hκ hr hx hs₀ hN
      hΩ hE hAmp hSource hDiff hCap
    have hDP := (hP ξ hξ).differentiableAt (isOpen_interior.mem_nhds hξ)
    change |deriv (fun t => P t + E (r • unitAngularPoint D t ζ)) ξ - deriv P ξ| ≤ ε
    rw [deriv_fun_add hDP hDiff, add_sub_cancel_left]
    exact hErr.trans hSmall

end MolecularGround.Fractional.ReciprocalCrossing
