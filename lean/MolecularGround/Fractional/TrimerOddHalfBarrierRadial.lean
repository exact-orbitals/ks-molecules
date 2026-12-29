module

public import MolecularGround.Fractional.TrimerCarrierDriftBounds
public import MolecularGround.Fractional.TrimerOddHalfBarrierDrift

/-! The reciprocal radial correction in the half-power odd barrier. -/

open Filter Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem invNorm_eq_weight {x : R3} (hx : x ≠ 0) :
    ‖x‖⁻¹ = carrierWeight 0 (-1) ‖x‖ := by
  rw [carrierWeight, neg_zero, zero_mul, zero_add, neg_one_mul, Real.exp_neg,
    Real.exp_log (norm_pos_iff.mpr hx)]

theorem oddHalfBarrier_radial_contDiff (K : ℝ) :
    ContDiffOn ℝ ∞ (fun x : R3 => 1 + K * ‖x‖⁻¹) ({0}ᶜ : Set R3) :=
  contDiffOn_const.add (contDiffOn_const.mul
    (contDiffOn_norm.inv fun _ hx => norm_ne_zero_iff.mpr hx))

/-- Exact carrier drift and gradient of the radial correction. -/
theorem oddHalfBarrier_radial_exact {K κ p : ℝ} {x : R3}
    (hK : 0 ≤ K) (hx : x ≠ 0) :
    let w := fun y : R3 => carrierWeight κ p ‖y‖
    let u := fun y : R3 => 1 + K * ‖y‖⁻¹
    gaugeDrift w u x = 2 * K * (κ - p / ‖x‖) / ‖x‖ ^ 2 ∧
      oddBarrierGrad u x = K / ‖x‖ ^ 2 := by
  intro w u
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hN : ({0}ᶜ : Set R3) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
  have hInvEq : (fun y : R3 => ‖y‖⁻¹) =ᶠ[𝓝 x] (fun y => carrierWeight 0 (-1) ‖y‖) :=
    Filter.Eventually.mono hN fun _ hy => invNorm_eq_weight hy
  have hLapHalf := carrierWeight_laplacian_half (κ := 0) (p := -1) hx
  have hLapInv : Δ (fun y : R3 => ‖y‖⁻¹) x = 0 := by
    have H : Δ (fun y : R3 => carrierWeight 0 (-1) ‖y‖) x / (2 * carrierWeight 0 (-1) r) = 0 := by
      simpa using hLapHalf
    rw [(InnerProductSpace.laplacian_congr_nhds hInvEq).eq_of_nhds]
    exact (div_eq_zero_iff.mp H).resolve_right (by positivity [show 0 < carrierWeight 0 (-1) r from Real.exp_pos _])
  have h2 : ContDiffAt ℝ 2 (fun y : R3 => ‖y‖) x := contDiffAt_norm ℝ hx
  have hInv2 : ContDiffAt ℝ 2 (fun y : R3 => ‖y‖⁻¹) x := h2.inv hr.ne'
  have hLapU : Δ u x = 0 := by
    have hConst : ContDiffAt ℝ 2 (fun _ : R3 => (1 : ℝ)) x := contDiffAt_const
    have hAdd : Δ u x =
        Δ (fun _ : R3 => (1 : ℝ)) x + Δ (K • (fun y : R3 => ‖y‖⁻¹)) x :=
      hConst.laplacian_add (hInv2.const_smul K)
    rw [hAdd, InnerProductSpace.laplacian_const, InnerProductSpace.laplacian_smul K hInv2]
    simp [hLapInv]
  have hNormD := (h2.differentiableAt (by simp)).hasFDerivAt
  have hU (i : Fin 3) : partialDeriv i u x = (-K / r ^ 2) * (x i / r) := by
    have H := ((((hasDerivAt_inv hr.ne').comp_hasFDerivAt x hNormD).const_mul K).const_add 1).fderiv
    dsimp only [Function.comp_apply] at H
    unfold partialDeriv
    change (fderiv ℝ (fun y : R3 => 1 + K * ‖y‖⁻¹) x) _ = _
    rw [H]
    simp only [smul_apply,smul_eq_mul]
    rw [fderiv_norm_apply hx, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply,star_trivial]
    field_simp [hr.ne']
    dsimp [r]
    ring
  have hW (i : Fin 3) : partialDeriv i w x / w x = (-κ + p / r) * (x i / r) := by
    have H := ((carrierWeight_deriv (κ := κ) (p := p) hr).comp_hasFDerivAt x hNormD).fderiv
    change fderiv ℝ (fun y : R3 => carrierWeight κ p ‖y‖) x = _ at H
    unfold partialDeriv
    change fderiv ℝ (fun y : R3 => carrierWeight κ p ‖y‖) x _ / carrierWeight κ p r = _
    rw [H]
    simp only [smul_apply,smul_eq_mul]
    rw [fderiv_norm_apply hx, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply,star_trivial]
    have hw : carrierWeight κ p r ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hr.ne',hw] <;> ring
  have hUnit : (∑ i : Fin 3, (x i / r) ^ 2) = 1 := by
    simp_rw [div_pow, ← Finset.sum_div]
    have H : r ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs,sq_abs]
    rw [← H,div_self (pow_ne_zero _ hr.ne')]
  constructor
  · rw [gaugeDrift,hLapU]
    simp only [smul_eq_mul,zero_add]
    have hSum : ∑ i : Fin 3, (partialDeriv i w x / w x) * partialDeriv i u x =
        ((-κ + p / r) * (-K / r ^ 2)) * ∑ i : Fin 3, (x i / r) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hU,hW]; ring
    rw [hSum,hUnit,mul_one]
    change 2 * ((-κ + p / r) * (-K / r ^ 2)) = _
    ring
  · unfold oddBarrierGrad
    simp_rw [hU,mul_pow,← Finset.mul_sum,hUnit,mul_one,Real.sqrt_sq_eq_abs]
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (sq_nonneg r))]
    ring

theorem oddHalfBarrier_radial_bounds {K κ p : ℝ} {x : R3}
    (hK : 0 ≤ K) (hκ : 0 < κ) (hx : x ≠ 0)
    (hKR : K ≤ ‖x‖) (hpR : 2 * |p| / κ ≤ ‖x‖) :
    let w := fun y : R3 => carrierWeight κ p ‖y‖
    let u := fun y : R3 => 1 + K * ‖y‖⁻¹
    1 ≤ u x ∧ u x ≤ 2 ∧ (K * κ / 2) / ‖x‖ ^ 2 ≤ gaugeDrift w u x ∧
      oddBarrierGrad u x ≤ K / ‖x‖ ^ 2 := by
  intro w u
  have hr := norm_pos_iff.mpr hx
  obtain ⟨hD,hG⟩ := oddHalfBarrier_radial_exact (κ := κ) (p := p) hK hx
  refine ⟨?_,?_,?_,hG.le⟩
  · change 1 ≤ 1 + K / ‖x‖
    linarith [div_nonneg hK hr.le]
  · change 1 + K / ‖x‖ ≤ 2
    linarith [(div_le_iff₀ hr).2 (by simpa using hKR : K ≤ 1 * ‖x‖)]
  · have hP : p / ‖x‖ ≤ κ / 2 := by
      apply (div_le_iff₀ hr).2
      have H := (div_le_iff₀ hκ).1 hpR
      linarith [le_abs_self p]
    rw [hD]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have H := mul_le_mul_of_nonneg_left (show κ / 2 ≤ κ - p / ‖x‖ by linarith) hK
    nlinarith [mul_nonneg hK hκ.le]

end MolecularGround.Fractional.ReciprocalCrossing
