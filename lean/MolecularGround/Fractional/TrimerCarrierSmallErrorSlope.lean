module

public import MolecularGround.Fractional.TrimerCarrierSliceLipschitz

/-! A homogeneous derivative bound for the same small tagged-state error. -/

open Set Filter Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Scaling the actual error before comparison makes the strict auxiliary
barrier margin proportional to its smallness scale. Neither the radial gauge
nor the reflected cap changes. -/
theorem centeredCarrier_slice_derivative_bound_scaled {D κ p M C r ξ ζ m s₀ ε : ℝ}
    (hD : 2 ≤ D) (hM : 0 ≤ M) (hC : 0 ≤ C) (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2)
    (hr : 2 * D ^ 2 ≤ r) (hm : |ξ| ≤ m) (hs₀ : 0 < s₀) (hN₀ : s₀ ≤ north D (chartPoint 1 ξ ζ))
    (hε : 0 < ε) {Ω : Set R3} (hΩ : IsOpen Ω) {E : R3 → ℝ} (hE : ContDiffOn ℝ ∞ E Ω)
    (hAmp : ∀ x ∈ Ω, |E x| ≤ ε * M) (hSource : ∀ x ∈ Ω, |scaledCarrierGauge D κ p E x| ≤ ε * C)
    (hDiff : DifferentiableAt ℝ (fun t => E (r • unitAngularPoint D t ζ)) ξ)
    (hCap : ∀ᶠ t in 𝓝[≠] ξ,
      let a := unitAngularPoint D ξ ζ
      let b := unitAngularPoint D t ζ
      |t| ≤ m ∧ s₀ ≤ north D (chartPoint 1 t ζ) ∧
      ∀ δ > 0, carrierHalfShell D δ (‖a - b‖⁻¹ • (a - b)) (‖a + b‖⁻¹ • (a + b)) ⊆
        Ω ∩ (angularBisectorReflection a b) ⁻¹' Ω) :
    |deriv (fun t => E (r • unitAngularPoint D t ζ)) ξ| ≤
      ε * (((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + m / s₀)) := by
  let F := fun x => ε⁻¹ * E x
  have hF : ContDiffOn ℝ ∞ F Ω := contDiffOn_const.mul hE
  have hCancel (a : ℝ) : ε⁻¹ * (ε * a) = a := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have hFamp (x : R3) (hx : x ∈ Ω) : |F x| ≤ M := by
    change |ε⁻¹ * E x| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
    exact (mul_le_mul_of_nonneg_left (hAmp x hx) (inv_nonneg.mpr hε.le)).trans_eq (hCancel M)
  have hFsource (x : R3) (hx : x ∈ Ω) : |scaledCarrierGauge D κ p F x| ≤ C := by
    change |scaledCarrierGauge D κ p (fun y => ε⁻¹ * E y) x| ≤ C
    rw [scaledCarrierGauge_const_mul D κ p ε⁻¹ ((hE.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)),
      abs_mul, abs_of_pos (inv_pos.mpr hε)]
    exact (mul_le_mul_of_nonneg_left (hSource x hx) (inv_nonneg.mpr hε.le)).trans_eq (hCancel C)
  have hFdiff : DifferentiableAt ℝ (fun t => F (r • unitAngularPoint D t ζ)) ξ :=
    hDiff.const_mul ε⁻¹
  have H := centeredCarrier_slice_derivative_bound hD hM hC hp hκ hr hm hs₀ hN₀ hΩ hF
    hFamp hFsource hFdiff hCap
  have hDer : deriv (fun t => F (r • unitAngularPoint D t ζ)) ξ =
      ε⁻¹ * deriv (fun t => E (r • unitAngularPoint D t ζ)) ξ :=
    (hDiff.hasDerivAt.const_mul ε⁻¹).deriv
  rw [hDer, abs_mul, abs_of_pos (inv_pos.mpr hε)] at H
  have H' := mul_le_mul_of_nonneg_left H hε.le
  rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at H'

/-- A small same-carrier error preserves the signed reference's interior
root and transverse lower slope. Both endpoint signs and the derivative
margin can now be paid by a vanishing physical error scale. -/
theorem centeredCarrier_smallError_root_slope {D κ p M C r ζ m s₀ l u ε d κ₀ : ℝ}
    (hD : 2 ≤ D) (hM : 0 ≤ M) (hC : 0 ≤ C) (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2)
    (hr : 2 * D ^ 2 ≤ r) (hs₀ : 0 < s₀) (hlu : l < u) (hε : 0 < ε)
    {Ω : Set R3} (hΩ : IsOpen Ω) {E : R3 → ℝ} (hE : ContDiffOn ℝ ∞ E Ω)
    (hAmp : ∀ x ∈ Ω, |E x| ≤ ε * M) (hSource : ∀ x ∈ Ω, |scaledCarrierGauge D κ p E x| ≤ ε * C)
    {P : ℝ → ℝ} (hP : DifferentiableOn ℝ P (interior (Icc l u)))
    (hPl : P l < -κ₀) (hPu : κ₀ < P u)
    (hPSlope : ∀ ξ ∈ interior (Icc l u), d + κ₀ ≤ deriv P ξ)
    (hEndpoints : r • unitAngularPoint D l ζ ∈ Ω ∧ r • unitAngularPoint D u ζ ∈ Ω)
    (hSmall : ε * M ≤ κ₀ ∧
      ε * (((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + m / s₀)) ≤ κ₀)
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
    exact (hAmp _ hEndpoints.1).trans hSmall.1
  · rw [add_sub_cancel_left]
    exact (hAmp _ hEndpoints.2).trans hSmall.1
  · exact hPSlope
  · intro ξ hξ
    obtain ⟨hx, hN, hDiff, hCap⟩ := hAngular ξ hξ
    have hErr := centeredCarrier_slice_derivative_bound_scaled hD hM hC hp hκ hr hx hs₀ hN hε
      hΩ hE hAmp hSource hDiff hCap
    have hDP := (hP ξ hξ).differentiableAt (isOpen_interior.mem_nhds hξ)
    change |deriv (fun t => P t + E (r • unitAngularPoint D t ζ)) ξ - deriv P ξ| ≤ κ₀
    rw [deriv_fun_add hDP hDiff, add_sub_cancel_left]
    exact hErr.trans hSmall.2

end MolecularGround.Fractional.ReciprocalCrossing
