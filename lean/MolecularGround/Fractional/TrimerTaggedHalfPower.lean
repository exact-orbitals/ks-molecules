module

public import MolecularGround.Fractional.TrimerTaggedNormEnergy
public import MolecularGround.Fractional.TrimerOddHalfBarrierDrift
public import MolecularGround.Fractional.TrimerPointwiseOddRatio

/-! Half-power drift of the full physical tagged norm in the common
radial carrier. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem halfPower_laplacian_mul {Ω : Set R3} (hΩ : IsOpen Ω)
    {x : R3} (hx : x ∈ Ω) {f g : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (hf0 : f x ≠ 0) :
    Δ (fun y => f y * g y) x =
      f x * Δ g x + g x * Δ f x + 2 * oddBarrierGradDot f g x := by
  have h := congrArg (f x * ·) (tagged_gauge_conjugation hΩ hx hf hg hf0)
  change f x * ((f x)⁻¹ * Δ (fun y => f y * g y) x) = _ at h
  rw [← mul_assoc,mul_inv_cancel₀ hf0,one_mul] at h
  rw [h]
  simp only [gaugeDrift,smul_eq_mul,oddBarrierGradDot]
  have hSum : f x * (∑ i : Fin 3, partialDeriv i f x / f x * partialDeriv i g x) =
      ∑ i : Fin 3, partialDeriv i f x * partialDeriv i g x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp [hf0]
  rw [mul_add,mul_add,mul_left_comm (f x) 2,hSum]
  field_simp [hf0]
  ring

private theorem halfPower_laplacian_sq {Ω : Set R3} (hΩ : IsOpen Ω) {x : R3} (hx : x ∈ Ω)
    {f : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hf0 : f x ≠ 0) :
    Δ (fun y => f y ^ 2) x = 2 * f x * Δ f x + 2 * (∑ i, partialDeriv i f x ^ 2) := by
  simp_rw [sq]
  rw [halfPower_laplacian_mul hΩ hx hf hf hf0]
  simp only [oddBarrierGradDot]
  ring

private theorem halfPower_partial_sq {x : R3} {f : R3 → ℝ} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : partialDeriv i (fun y => f y ^ 2) x =
      2 * f x * partialDeriv i f x := by
  unfold partialDeriv
  change fderiv ℝ (f ^ 2) x _ = _
  rw [fderiv_pow 2 hf]
  simp [smul_eq_mul]

omit [CompleteSpace H] in
private theorem normalized_gradient_energy {u : H} {G : Fin 3 → H}
    {w A : ℝ} {dw dA : Fin 3 → ℝ}
    (hA : ‖u‖ = A) (hder : ∀ i, ⟪u,G i⟫_ℝ = A * dA i) :
    (∑ i, ‖G i‖ ^ 2) - (∑ i, dA i ^ 2) =
      (∑ i, ‖G i - (dw i / w) • u‖ ^ 2) - ∑ i, (dA i - (dw i / w) * A) ^ 2 := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hA,
    real_inner_smul_right,real_inner_comm u (G i),hder i]
  ring

/-- At the actual almost-everywhere Sobolev derivatives, the half-power
drift keeps the complete normalized vector energy and its positive radial
norm derivative term. -/
theorem taggedHalfPower_gauge_identity {u l : R3 → H} {G : Fin 3 → R3 → H}
    (hu : HasH2Laplacian u G l) {Ω : Set R3} (hΩ : IsOpen Ω)
    {A w z : R3 → ℝ} (hA : ContDiffOn ℝ ∞ A Ω) (hw : ContDiffOn ℝ ∞ w Ω)
    (hz : ContDiffOn ℝ ∞ z Ω) (hAe : A =ᵐ[volume] fun x => ‖u x‖)
    (hAeq : EqOn A (fun y => w y * z y ^ 2) Ω)
    (hwP : ∀ x ∈ Ω, 0 < w x) (hzP : ∀ x ∈ Ω, 0 < z x) :
    ∀ᵐ x ∂volume, x ∈ Ω →
      gaugeDrift A z x =
        (⟪u x,l x⟫_ℝ - (A x)^2 * (Δ w x / w x) +
          ∑ i, ‖G i x - (partialDeriv i w x / w x) • u x‖ ^ 2) /
            (2 * (w x)^2 * (z x)^3) + oddBarrierGrad z x ^ 2 / z x := by
  have hASq : ContDiffOn ℝ ∞ (fun y => A y ^ 2) Ω := hA.pow 2
  have hASe : (fun y => A y ^ 2) =ᵐ[volume] fun y => ‖u y‖ ^ 2 :=
    hAe.mono fun _ h => congrArg (· ^ 2) h
  filter_upwards [hAe,taggedNorm_sq_derivatives_ae hu hΩ hASq hASe] with x hAu hρ hx
  have hN := hΩ.mem_nhds hx
  have hw0 := (hwP x hx).ne'
  have hz0 := (hzP x hx).ne'
  have hAeqx := hAeq hx
  have hA0 : A x ≠ 0 := hAeqx ▸ mul_ne_zero hw0 (pow_ne_zero _ hz0)
  have hAd := (hA.contDiffAt hN).differentiableAt (by simp)
  have hwd := (hw.contDiffAt hN).differentiableAt (by simp)
  have hzd := (hz.contDiffAt hN).differentiableAt (by simp)
  have hdA (i : Fin 3) : partialDeriv i A x =
      w x * (2 * z x * partialDeriv i z x) + partialDeriv i w x * z x ^ 2 := by
    unfold partialDeriv at ⊢
    have he : A =ᶠ[𝓝 x] fun y => w y * z y ^ 2 := Filter.Eventually.mono hN hAeq
    rw [he.fderiv_eq]
    change fderiv ℝ (fun y => w y * (z ^ 2) y) x _ = _
    rw [fderiv_fun_mul hwd (hzd.pow 2),fderiv_pow 2 hzd]
    simp only [add_apply,smul_apply,smul_eq_mul,Pi.pow_apply]
    ring
  have hInner (i : Fin 3) : ⟪u x,G i x⟫_ℝ = A x * partialDeriv i A x := by
    have h := (hρ hx).1 i
    rw [halfPower_partial_sq hAd] at h
    linarith
  have hLap : A x * Δ A x = ⟪u x,l x⟫_ℝ +
      ((∑ i, ‖G i x‖ ^ 2) - ∑ i, partialDeriv i A x ^ 2) := by
    have h := (hρ hx).2
    rw [halfPower_laplacian_sq hΩ hx hA hA0] at h
    linarith
  rw [normalized_gradient_energy hAu.symm hInner] at hLap
  let S := ∑ i, partialDeriv i z x ^ 2
  have hNormTerm : (∑ i, (partialDeriv i A x - (partialDeriv i w x / w x) * A x) ^ 2) =
      4 * (w x)^2 * (z x)^2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdA,hAeqx]
    field_simp [hw0]
    ring
  rw [hNormTerm] at hLap
  have hLapA : Δ A x =
      w x * (2 * z x * Δ z x + 2 * S) + z x ^ 2 * Δ w x +
        4 * z x * oddBarrierGradDot w z x := by
    have he : A =ᶠ[𝓝 x] fun y => w y * z y ^ 2 := Filter.Eventually.mono hN hAeq
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
      halfPower_laplacian_mul hΩ hx hw (hz.pow 2) hw0,
      halfPower_laplacian_sq hΩ hx hz hz0]
    have hs : oddBarrierGradDot w (fun y => z y ^ 2) x = 2 * z x * oddBarrierGradDot w z x := by
      simp only [oddBarrierGradDot,halfPower_partial_sq hzd,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    dsimp [S]
    ring
  have hGauge : gaugeDrift A z x = Δ z x +
        2 * (oddBarrierGradDot w z x / w x) + 4 * S / z x := by
    simp only [gaugeDrift,smul_eq_mul]
    have he : ∑ i, (partialDeriv i A x / A x) * partialDeriv i z x =
        oddBarrierGradDot w z x / w x + 2 * S / z x := by
      simp only [oddBarrierGradDot,S,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdA,hAeqx]
      field_simp [hw0,hz0]
      ring
    rw [he]
    ring
  have hGrad : oddBarrierGrad z x ^ 2 = S :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hGauge,hGrad,hAeqx]
  rw [hLapA,hAeqx] at hLap
  field_simp [hw0,hz0]
  linear_combination hLap

/-- The full-vector form floor and normalized-gradient lower bound yield
the half-power inequality everywhere on the smooth exterior patch. -/
theorem taggedHalfPower_gauge_lower {u l : R3 → H} {G : Fin 3 → R3 → H}
    (hu : HasH2Laplacian u G l) {Ω : Set R3} (hΩ : IsOpen Ω) (hOff : Ω ⊆ ({0}ᶜ : Set R3))
    {A w z : R3 → ℝ} (hA : ContDiffOn ℝ ∞ A Ω) (hw : ContDiffOn ℝ ∞ w Ω)
    (hz : ContDiffOn ℝ ∞ z Ω) (hAe : A =ᵐ[volume] fun x => ‖u x‖)
    (hAeq : EqOn A (fun y => w y * z y ^ 2) Ω)
    (hwP : ∀ x ∈ Ω, 0 < w x) (hzP : ∀ x ∈ Ω, 0 < z x) {c C : ℝ}
    (hFloor : ∀ᵐ x ∂volume, x ∈ Ω →
      -(2 * C * (A x)^2 / ‖x‖^2) ≤ ⟪u x,l x⟫_ℝ - (A x)^2 * (Δ w x / w x))
    (hGrad : ∀ᵐ x ∂volume, x ∈ Ω → 2 * c * (w x)^2 / ‖x‖^2 ≤
      ∑ i, ‖G i x - (partialDeriv i w x / w x) • u x‖ ^ 2) :
    ∀ x ∈ Ω, (c / (z x)^3 - C * z x) / ‖x‖^2 + oddBarrierGrad z x ^ 2 / z x ≤ gaugeDrift A z x := by
  let lo := fun x => (c / (z x)^3 - C * z x) / ‖x‖^2 + oddBarrierGrad z x ^ 2 / z x
  have hI : ∀ᵐ x ∂volume, x ∈ Ω → lo x ≤ gaugeDrift A z x := by
    filter_upwards [taggedHalfPower_gauge_identity hu hΩ hA hw hz hAe hAeq hwP hzP,hFloor,hGrad]
      with x hEq hF hG hx
    have hpos := hzP x hx
    have hwp := hwP x hx
    have hr := norm_pos_iff.mpr (hOff hx)
    have hAx : A x = w x * z x ^ 2 := hAeq hx
    have hS := add_le_add (hF hx) (hG hx)
    have hL := div_le_div_of_nonneg_right hS (show 0 ≤ 2 * (w x)^2 * (z x)^3 by positivity)
    rw [hEq hx]
    dsimp only [lo]
    refine add_le_add ?_ le_rfl
    refine le_trans (le_of_eq ?_) hL
    rw [hAx]
    field_simp [hpos.ne',hwp.ne',hr.ne']
    <;> ring
  have hlo : ContinuousOn lo Ω := by
    have hzc := hz.continuousOn
    have hnz : ∀ x ∈ Ω, z x ≠ 0 := fun x hx => (hzP x hx).ne'
    have hrnz : ∀ x ∈ Ω, ‖x‖^2 ≠ 0 := fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr (hOff hx))
    have hg : ContinuousOn (fun x => oddBarrierGrad z x ^ 2) Ω := by
      have hG : (fun x => oddBarrierGrad z x ^ 2) = fun x => ∑ i, partialDeriv i z x ^ 2 := by
        funext
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hG]
      exact continuousOn_finsetSum _ fun i _ => ((contDiffOn_partialDeriv hΩ hz i).continuousOn).pow 2
    refine (((continuousOn_const.div (hzc.pow 3) fun x hx => pow_ne_zero _ (hnz x hx)).sub
      (continuousOn_const.mul hzc)).div (continuous_norm.continuousOn.pow 2) hrnz).add (hg.div hzc hnz)
  have hG := continuousOn_gaugeDrift hΩ hA hz fun x hx =>
    (hAeq hx).symm ▸ mul_ne_zero (hwP x hx).ne' (pow_ne_zero _ (hzP x hx).ne')
  have he : EqOn (fun x => max (lo x) (gaugeDrift A z x)) (gaugeDrift A z) Ω := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hΩ (hlo.sup hG) hG
    apply (ae_restrict_iff' hΩ.measurableSet).2
    exact hI.mono fun x hx hxΩ => max_eq_right (hx hxΩ)
  exact fun x hx => (le_max_left _ _).trans_eq (he hx)

end MolecularGround.Fractional.ReciprocalCrossing
