module

public import MolecularGround.Fractional.TrimerBridgeGram

/-! The weighted longitudinal chord bound on a bridge. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private theorem integral_sq_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [inner_eq_integral_of_ae hf.coeFn_toLp hg.coeFn_toLp,
    inner_eq_integral_of_ae hf.coeFn_toLp hf.coeFn_toLp,
    inner_eq_integral_of_ae hg.coeFn_toLp hg.coeFn_toLp] at h
  simpa only [Real.inner_apply, sq] using h

/-- A longitudinal chord is bounded by weighted derivative energy times
the reciprocal longitudinal integral. The only endpoint hypothesis is
Newton–Leibniz, so this applies to absolutely continuous slices. -/
theorem weighted_bridge_chord {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {w : ℝ → ℝ} {dU : ℝ → H} {za zb : H} {a b : ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 < w x)
    (hE : MemLp (fun x => √(w x) * ‖dU x‖) 2 (volume.restrict (Set.Ioc a b)))
    (hR : MemLp (fun x => (√(w x))⁻¹) 2 (volume.restrict (Set.Ioc a b)))
    (hFTC : (∫ x in Set.Ioc a b, dU x) = zb - za) :
    ‖zb - za‖ ^ 2 ≤ (∫ x in Set.Ioc a b, w x * ‖dU x‖ ^ 2) *
      ∫ x in Set.Ioc a b, (w x)⁻¹ := by
  let μ := volume.restrict (Set.Ioc a b)
  let f : ℝ → ℝ := fun x => √(w x) * ‖dU x‖
  let g : ℝ → ℝ := fun x => (√(w x))⁻¹
  have hfg : (fun x => f x * g x) =ᵐ[μ] fun x => ‖dU x‖ := hw.mono fun x hx => by
    dsimp only [f, g]
    rw [mul_comm (√(w x)) _, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne', mul_one]
  have hf : (fun x => f x ^ 2) =ᵐ[μ] fun x => w x * ‖dU x‖ ^ 2 := hw.mono fun x hx => by
    simp only [f, mul_pow, Real.sq_sqrt hx.le]
  have hg : (fun x => g x ^ 2) =ᵐ[μ] fun x => (w x)⁻¹ := hw.mono fun x hx => by
    simp only [g, inv_pow, Real.sq_sqrt hx.le]
  have hCS := integral_sq_mul_le hE hR
  change (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ at hCS
  rw [integral_congr_ae hfg, integral_congr_ae hf, integral_congr_ae hg] at hCS
  have hn := norm_integral_le_integral_norm (μ := μ) dU
  change ‖∫ x in Set.Ioc a b, dU x‖ ≤ ∫ x in Set.Ioc a b, ‖dU x‖ at hn
  rw [hFTC] at hn
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hCS

/-- Dividing by the positive reciprocal integral gives the bridge lower
bound in the units used for the longitudinal comparison. -/
theorem weighted_bridge_energy_ge {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {w : ℝ → ℝ} {dU : ℝ → H} {za zb : H} {a b : ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 < w x)
    (hE : MemLp (fun x => √(w x) * ‖dU x‖) 2 (volume.restrict (Set.Ioc a b)))
    (hR : MemLp (fun x => (√(w x))⁻¹) 2 (volume.restrict (Set.Ioc a b)))
    (hR₀ : 0 < ∫ x in Set.Ioc a b, (w x)⁻¹)
    (hFTC : (∫ x in Set.Ioc a b, dU x) = zb - za) :
    ‖zb - za‖ ^ 2 / (∫ x in Set.Ioc a b, (w x)⁻¹) ≤ ∫ x in Set.Ioc a b, w x * ‖dU x‖ ^ 2 :=
  (div_le_iff₀ hR₀).2 (weighted_bridge_chord hw hE hR hFTC)

end MolecularGround.Fractional
