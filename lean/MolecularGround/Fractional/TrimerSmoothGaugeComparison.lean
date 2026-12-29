module

public import MolecularGround.Fractional.TrimerWeightedGaugePairing
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth convex positive truncation for the weighted crossing
comparison. Its support records the lateral and finite radial boundary. -/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Smooth convex truncation that vanishes precisely on the nonpositive half-line. -/
def gaugePositive (x : ℝ) : ℝ := ∫ y in 0..x, expNegInvGlue y

private theorem hasDerivAt_gaugePositive (x : ℝ) : HasDerivAt gaugePositive (expNegInvGlue x) x := by
  have hc := (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem gaugePositive_deriv : deriv gaugePositive = expNegInvGlue :=
  funext fun x => (hasDerivAt_gaugePositive x).deriv

private theorem contDiff_gaugePositive : ContDiff ℝ ∞ gaugePositive := by
  apply (contDiff_all_iff_nat (𝕜 := ℝ) (f := gaugePositive)).2
  intro n
  cases n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaugePositive x).continuousAt)
  | succ n =>
    rw [Nat.cast_succ]
    exact contDiff_succ_iff_deriv.2 ⟨fun x => (hasDerivAt_gaugePositive x).differentiableAt,
      by simp, by rw [gaugePositive_deriv]; exact expNegInvGlue.contDiff⟩

private theorem gaugePositive_zero {x : ℝ} (hx : x ≤ 0) : gaugePositive x = 0 := by
  rw [gaugePositive, intervalIntegral.integral_symm]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun y hy => ?_)]
  · simp
  · rw [uIcc_of_le hx] at hy
    exact expNegInvGlue.zero_of_nonpos hy.2

private theorem gaugePositive_pos {x : ℝ} (hx : 0 < x) : 0 < gaugePositive x :=
  intervalIntegral.integral_pos hx ((show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).continuous.continuousOn)
    (fun y _ => expNegInvGlue.nonneg y) ⟨x, ⟨hx.le, le_rfl⟩, expNegInvGlue.pos_of_pos hx⟩

private theorem gaugePositive_mono : Monotone gaugePositive := by
  apply monotone_of_deriv_nonneg (fun x => (hasDerivAt_gaugePositive x).differentiableAt)
  intro x
  rw [gaugePositive_deriv]
  exact expNegInvGlue.nonneg x

private theorem partialDeriv_comp_scalar {u : R3 → ℝ} {x : R3} {F : ℝ → ℝ}
    (hF : DifferentiableAt ℝ F (u x)) (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    partialDeriv i (F ∘ u) x = deriv F (u x) * partialDeriv i u x := by
  unfold partialDeriv
  rw [fderiv_comp x hF hu]
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

private theorem laplacian_sum_at {u : R3 → ℝ} {x : R3} (hu : ContDiffAt ℝ ∞ u x) :
    Δ u x = ∑ i, partialDeriv i (partialDeriv i u) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold partialDeriv
  rw [fderiv_clm_apply hD (differentiableAt_const _), iteratedFDeriv_two_apply]
  simp

private theorem gaugeDrift_gaugePositive {Ω : Set R3} (hΩ : IsOpen Ω)
    {A u : R3 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {x : R3} (hx : x ∈ Ω) :
    gaugeDrift A (gaugePositive ∘ u) x =
      expNegInvGlue (u x) * gaugeDrift A u x +
        deriv expNegInvGlue (u x) * (∑ i, partialDeriv i u x ^ 2) := by
  have huD {y : R3} (hy : y ∈ Ω) : DifferentiableAt ℝ u y :=
    (hu.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hp (i : Fin 3) {y : R3} (hy : y ∈ Ω) :
      partialDeriv i (gaugePositive ∘ u) y = expNegInvGlue (u y) * partialDeriv i u y := by
    rw [partialDeriv_comp_scalar ((hasDerivAt_gaugePositive _).differentiableAt) (huD hy), gaugePositive_deriv]
  have he (i : Fin 3) :
      partialDeriv i (partialDeriv i (gaugePositive ∘ u)) x =
        expNegInvGlue (u x) * partialDeriv i (partialDeriv i u) x +
          deriv expNegInvGlue (u x) * partialDeriv i u x ^ 2 := by
    have heq : partialDeriv i (gaugePositive ∘ u) =ᶠ[𝓝 x]
        fun y => expNegInvGlue (u y) * partialDeriv i u y :=
      Filter.Eventually.mono (hΩ.mem_nhds hx : Ω ∈ 𝓝 x) fun y hy => hp i hy
    have hs : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
    have hd : DifferentiableAt ℝ (fun y => expNegInvGlue (u y)) x :=
      (hs.differentiable (by simp) (u x)).comp x (huD hx)
    have hdi := ((contDiffOn_partialDeriv hΩ hu i).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have hfd := congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) heq.fderiv_eq
    change partialDeriv i (partialDeriv i (gaugePositive ∘ u)) x =
      partialDeriv i (fun y => expNegInvGlue (u y) * partialDeriv i u y) x at hfd
    rw [hfd, partialDeriv_mul hd hdi]
    change _ + partialDeriv i (expNegInvGlue ∘ u) x * _ = _
    rw [partialDeriv_comp_scalar (hs.differentiable (by simp) (u x)) (huD hx)]
    ring
  have hLap : Δ (gaugePositive ∘ u) x =
      expNegInvGlue (u x) * Δ u x + deriv expNegInvGlue (u x) * (∑ i, partialDeriv i u x ^ 2) := by
    rw [laplacian_sum_at ((contDiff_gaugePositive.comp_contDiffOn hu).contDiffAt (hΩ.mem_nhds hx)),
      laplacian_sum_at (hu.contDiffAt (hΩ.mem_nhds hx))]
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hTerm :
      (∑ i, (partialDeriv i A x / A x) * partialDeriv i (gaugePositive ∘ u) x) =
        expNegInvGlue (u x) * ∑ i, (partialDeriv i A x / A x) * partialDeriv i u x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp i hx]
    ring
  simp only [gaugeDrift, smul_eq_mul, hLap, hTerm]
  ring

/-- The difference need only be a subsolution where it is positive.
Its smooth truncation converts this to the checked weighted comparison. -/
theorem smoothGaugeComparison {Ω : Set R3} (hΩ : IsOpen Ω)
    {A u ρ : R3 → ℝ} (hρ : Continuous ρ) (hρP : ∀ x, 0 < ρ x) (hρI : Integrable ρ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hAsq : ∀ x ∈ Ω, A x ^ 2 = ρ x)
    (hu : ContDiffOn ℝ ∞ u Ω) (hSupp : tsupport (gaugePositive ∘ u) ⊆ Ω)
    {M : ℝ} (hM : ∀ x, u x ≤ M) (hSub : ∀ x ∈ Ω, 0 < u x → 0 ≤ gaugeDrift A u x)
    {x₀ : R3} (hZero : u x₀ ≤ 0) : ∀ x, u x ≤ 0 := by
  let z := gaugePositive ∘ u
  have hz : ContDiff ℝ ∞ z := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Ω
    · exact (contDiff_gaugePositive.comp_contDiffOn hu).contDiffAt (hΩ.mem_nhds hx)
    · have hn : z =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport z).isOpen_compl.mem_nhds (fun h => hx (hSupp h))] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact contDiffAt_const.congr_of_eventuallyEq hn
  have hAnz (x : R3) (hx : x ∈ Ω) : A x ≠ 0 := by
    intro he
    have h := hAsq x hx
    simp [he] at h
    exact (hρP x).ne' h.symm
  have hDz (x : R3) (hx : x ∈ Ω) : 0 ≤ gaugeDrift A z x := by
    change 0 ≤ gaugeDrift A (gaugePositive ∘ u) x
    rw [gaugeDrift_gaugePositive hΩ hu hx]
    refine add_nonneg ?_ (mul_nonneg expNegInvGlue.monotone.deriv_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg _))
    by_cases hp : 0 < u x
    · exact mul_nonneg (expNegInvGlue.nonneg _) (hSub x hx hp)
    · simp [expNegInvGlue.zero_of_nonpos (le_of_not_gt hp)]
  have hWeakA := weightedSubsolution_of_gaugeDrift_nonneg hΩ hA hz.contDiffOn hAnz hDz
  have hWeak : WeightedSubsolution Ω ρ (fun i => partialDeriv i z) := by
    intro η dη hη hηc hηΩ hη₀
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hWeakA η dη hη hηc hηΩ hη₀)
    have he : ∀ᵐ x, ∀ i, x ∉ tsupport η → dη i x = 0 :=
      ae_all_iff.2 (hη.weak.gradient_eq_zero hη.gradient)
    filter_upwards [he] with x hx
    by_cases hxs : x ∈ tsupport η
    · rw [hAsq x (hηΩ hxs)]
    · simp [hx _ hxs]
  have hzN (x : R3) : 0 ≤ z x := by
    change 0 ≤ gaugePositive (u x)
    by_cases hp : 0 < u x
    · exact (gaugePositive_pos hp).le
    · rw [gaugePositive_zero (le_of_not_gt hp)]
  have hzM : ∀ᵐ x, |z x| ≤ gaugePositive M :=
    ae_of_all _ fun x => by rw [abs_of_nonneg (hzN x)]; exact gaugePositive_mono (hM x)
  have hZ := weightedSubsolution_eq_zero hρ hρP hρI hz.continuous (IsLocalH1.of_contDiff hz)
    (ae_of_all _ hzN) hzM hSupp hWeak (gaugePositive_zero hZero)
  intro x
  by_contra! hx
  have h := congrFun hZ x
  exact (gaugePositive_pos hx).ne' h

end MolecularGround.Fractional.ReciprocalCrossing
