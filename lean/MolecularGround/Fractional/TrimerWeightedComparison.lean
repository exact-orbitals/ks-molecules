module

public import MolecularGround.Fractional.TrimerTaggedReduction
public import MolecularGround.Analysis.LocalH1
public import MolecularGround.Analysis.CosineCutoffs
public import MolecularGround.Analysis.Smoothing

/-! The weighted cutoff test for the difference in the crossing comparison. -/

open MeasureTheory Set Filter
open ContinuousLinearMap
open scoped ContDiff ENNReal Topology Convolution

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Weak subsolution inequality in the density weight, with admissible
nonnegative compact Sobolev tests. -/
def WeightedSubsolution (Ω : Set R3) (ρ : R3 → ℝ) (g : Fin 3 → R3 → ℝ) : Prop :=
  ∀ (η : R3 → ℝ) (dη : Fin 3 → R3 → ℝ),
    IsLocalH1 Set.univ η dη → HasCompactSupport η → tsupport η ⊆ Ω →
    (∀ᵐ x, 0 ≤ η x) → (∫ x, ρ x * ∑ i, g i x * dη i x) ≤ 0

private theorem cutoff_young (a b : ℝ) : a ^ 2 / 2 - 2 * b ^ 2 ≤ a ^ 2 + 2 * a * b := by
  nlinarith [sq_nonneg (a + 2 * b)]

/-- Exact Caccioppoli estimate from the admissible test `χ² z`.
The assumed support inclusion is the condition that the positive difference
already vanishes near the finite radial and lateral boundaries. -/
theorem weightedCutoff_test {Ω : Set R3} {ρ z χ : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hz : IsLocalH1 univ z g) (hz₀ : ∀ᵐ x, 0 ≤ z x)
    (hχ : IsTest χ) (hWeak : WeightedSubsolution Ω ρ g)
    (hSupp : tsupport (fun x => χ x ^ 2 * z x) ⊆ Ω) :
    Integrable (fun x => ρ x * (χ x ^ 2 * ∑ i, g i x ^ 2)) ∧
    Integrable (fun x => ρ x * (z x ^ 2 * ∑ i, partialDeriv i χ x ^ 2)) ∧
    (∫ x, ρ x * (χ x ^ 2 * ∑ i, g i x ^ 2)) ≤
      4 * ∫ x, ρ x * (z x ^ 2 * ∑ i, partialDeriv i χ x ^ 2) := by
  let dχ := fun i x => partialDeriv i χ x
  let η := fun x => χ x ^ 2 * z x
  let dη := fun i x => χ x ^ 2 * g i x + (2 * χ x * dχ i x) * z x
  have hc : IsLocalH1 univ χ dχ := IsLocalH1.of_contDiff hχ.smooth
  have hη : IsLocalH1 univ η dη := by
    convert (hc.mul isOpen_univ hc).mul isOpen_univ hz using 1
    · funext x
      simp [η, pow_two]
    · funext i x
      simp only [dη]
      ring
  have hηc : HasCompactSupport η := (hχ.compact.comp_left (g := fun y : ℝ => y ^ 2) (by simp)).mul_right
  have hLe := hWeak η dη hη hηc hSupp (hz₀.mono fun x hx => mul_nonneg (sq_nonneg _) hx)
  have hρL : LocallyMemLp univ ρ ∞ := LocallyMemLp.of_continuousOn hρ.continuousOn
  have hχL := hc.bounded
  have hzL := hz.bounded
  have hG : LocallyMemLp univ (fun x => ∑ i, g i x ^ 2) 1 := .sum fun i _ => by
    simpa only [Real.norm_eq_abs, sq_abs] using (hz.gradient i).sq_norm
  have hD : LocallyMemLp univ (fun x => ∑ i, dχ i x ^ 2) 1 := .sum fun i _ => by
    simpa only [Real.norm_eq_abs, sq_abs] using (hc.gradient i).sq_norm
  have hE : Integrable (fun x => ρ x * (χ x ^ 2 * ∑ i, g i x ^ 2)) := by
    have hh := hρL.mul (r := 1) ((hχL.mul (r := ∞) hχL).mul (r := 1) hG)
    simp only [← pow_two] at hh
    exact hh.integrable_of_eq_zero hχ.compact.isCompact (ae_of_all _ fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])
  have hT : Integrable (fun x => ρ x * (z x ^ 2 * ∑ i, dχ i x ^ 2)) := by
    have hh := hρL.mul (r := 1) ((hzL.mul (r := ∞) hzL).mul (r := 1) hD)
    simp only [← pow_two] at hh
    exact hh.integrable_of_eq_zero hχ.compact.isCompact (ae_of_all _ fun x hx => by
      simp only [dχ, partialDeriv_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, mul_zero])
  have hL : Integrable (fun x => ρ x * ∑ i, g i x * dη i x) := by
    have hh := hρL.mul (r := 1) (.sum (s := Finset.univ) fun i _ =>
      (hz.gradient i).mul (r := 1) (hη.gradient i))
    refine hh.integrable_of_eq_zero hηc.isCompact ?_
    filter_upwards [ae_all_iff.2 hη.gradient_eq_zero] with x hx hxs
    simp [fun i => hx i hxs]
  refine ⟨hE, hT, ?_⟩
  have hpt (x : R3) : (1 / 2 : ℝ) * (ρ x * (χ x ^ 2 * ∑ i, g i x ^ 2)) -
      2 * (ρ x * (z x ^ 2 * ∑ i, dχ i x ^ 2)) ≤ ρ x * ∑ i, g i x * dη i x := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ =>
      cutoff_young (χ x * g i x) (z x * dχ i x)
    have hsum' : (χ x ^ 2 * ∑ i, g i x ^ 2) / 2 - 2 * (z x ^ 2 * ∑ i, dχ i x ^ 2) ≤
        ∑ i, g i x * dη i x := by
      simpa only [Fin.sum_univ_three, dη] using (by
        simp only [Fin.sum_univ_three] at hsum
        nlinarith only [hsum])
    nlinarith only [mul_le_mul_of_nonneg_left hsum' (hρ₀ x)]
  have hI := integral_mono ((hE.const_mul (1 / 2)).sub (hT.const_mul 2)) hL hpt
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hE.const_mul (1 / 2)) (hT.const_mul 2), integral_const_mul,
    integral_const_mul] at hI
  linarith only [hI, hLe]

/-- Exhaust the exterior patch with the provider's smooth radial cutoffs.
Finite mass pays the cutoff error. The positive difference has zero gradient
and no decay of the positive difference itself is needed. -/
theorem weightedSubsolution_gradient_zero {Ω : Set R3} {ρ z : R3 → ℝ}
    {g : Fin 3 → R3 → ℝ} (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x)
    (hρI : Integrable ρ) (hz : IsLocalH1 univ z g) (hz₀ : ∀ᵐ x, 0 ≤ z x)
    {M : ℝ} (hM : ∀ᵐ x, |z x| ≤ M) (hSupport : tsupport z ⊆ Ω)
    (hWeak : WeightedSubsolution Ω ρ g) :
    ∀ᵐ x : R3, ∀ i, g i x = 0 := by
  obtain ⟨θ, B, hTest, hOne, hB⟩ := exists_cosCutoff
  let χ := fun n x => Real.cos (θ n x)
  let G := fun x => ρ x * ∑ i, g i x ^ 2
  have hG₀ : ∀ x, 0 ≤ G x := fun x =>
    mul_nonneg (hρ₀ x).le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hC (n : ℕ) := weightedCutoff_test hρ (fun x => (hρ₀ x).le) hz hz₀ (hTest n).isTest
    hWeak (tsupport_mul_subset_right.trans hSupport)
  have hD (n : ℕ) (x : R3) : ∑ i, partialDeriv i (χ n) x ^ 2 ≤ B n := by
    simp_rw [χ, partialDeriv_cos (hTest n).smooth, mul_pow, ← Finset.mul_sum]
    have hSin : (-Real.sin (θ n x)) ^ 2 ≤ 1 := by
      rw [neg_sq, ← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hSin).trans
      ((hTest n).grad_le x)
  have hB₀ (n : ℕ) : 0 ≤ B n :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hD n 0)
  have hError (n : ℕ) :
      (∫ x, ρ x * (χ n x ^ 2 * ∑ i, g i x ^ 2)) ≤ (4 * (M ^ 2 * ∫ x, ρ x)) * B n := by
    have hpt : (fun x => ρ x * (z x ^ 2 * ∑ i, partialDeriv i (χ n) x ^ 2)) ≤ᵐ[volume]
        fun x => (M ^ 2 * B n) * ρ x := by
      filter_upwards [hM] with x hx
      have hM₂ : z x ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hx 2)
      have h := mul_le_mul hM₂ (hD n x) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left h (hρ₀ x).le).trans_eq (mul_comm _ _)
    have h := integral_mono_ae (hC n).2.1 (hρI.const_mul _) hpt
    rw [integral_const_mul] at h
    exact ((hC n).2.2.trans (mul_le_mul_of_nonneg_left h (by norm_num))).trans_eq (by ring)
  have hLocal : LocallyMemLp univ G 1 := by
    have hp : LocallyMemLp univ ρ ∞ := LocallyMemLp.of_continuousOn hρ.continuousOn
    have hl : LocallyMemLp univ (fun x => ∑ i, g i x ^ 2) 1 := .sum fun i _ => by
      simpa only [Real.norm_eq_abs, sq_abs] using (hz.gradient i).sq_norm
    exact hp.mul (r := 1) hl
  have hZero (m : ℕ) : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : R3) (m : ℝ))), G x = 0 := by
    let K := Metric.closedBall (0 : R3) (m : ℝ)
    have hKi : IntegrableOn G K := memLp_one_iff_integrable.mp (hLocal K (subset_univ _) (isCompact_closedBall _ _))
    have hLm : Tendsto (fun n => (4 * (M ^ 2 * ∫ x, ρ x)) * B n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hB.const_mul (4 * (M ^ 2 * ∫ x, ρ x))
    have hLe : (∫ x in K, G x) ≤ 0 := by
      apply ge_of_tendsto hLm
      filter_upwards [hOne (m : ℝ)] with n hn
      have hEq : (∫ x in K, G x) = ∫ x in K, ρ x * (χ n x ^ 2 * ∑ i, g i x ^ 2) := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro x hx
        simp [χ, hn x (by simpa only [mem_closedBall_zero_iff] using hx), G]
      rw [hEq]
      exact (setIntegral_le_integral (hC n).1 (ae_of_all _ fun x => by
        exact mul_nonneg (hρ₀ x).le (mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).trans (hError n)
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hG₀) hKi).mp
      (hLe.antisymm (integral_nonneg hG₀))
  have hAE : ∀ᵐ x : R3, ∀ m : ℕ, x ∈ Metric.closedBall (0 : R3) (m : ℝ) → G x = 0 :=
    ae_all_iff.2 fun m => (ae_restrict_iff' measurableSet_closedBall).mp (hZero m)
  filter_upwards [hAE] with x hx i
  obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
  have hZ := hx m (mem_closedBall_zero_iff.mpr hm)
  have hs : ∑ j, g j x ^ 2 = 0 := (mul_eq_zero.mp hZ).resolve_left (hρ₀ x).ne'
  have hSingle := Finset.single_le_sum (f := fun j => g j x ^ 2)
    (fun j _ => sq_nonneg (g j x)) (Finset.mem_univ i)
  rw [hs] at hSingle
  nlinarith [sq_nonneg (g i x)]

/-- A continuous locally Sobolev function with zero global weak gradient
is constant. The proof uses the same approximate identities as the provider. -/
theorem continuous_eq_of_weakGradient_zero {z : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (hCont : Continuous z) (hz : HasWeakGradientOn univ z g)
    (hg : ∀ᵐ x : R3, ∀ i, g i x = 0) (x y : R3) : z x = z y := by
  let b : ℕ → ContDiffBump (0 : R3) := fun n =>
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  let f := fun n => (b n).normed volume ⋆[lsmul ℝ ℝ, volume] z
  have hη (n : ℕ) : IsTest ((b n).normed volume) :=
    ⟨(b n).contDiff_normed, (b n).hasCompactSupport_normed⟩
  have hfl : LocallyIntegrable z volume := hCont.locallyIntegrable
  have hdf (n : ℕ) (i : Fin 3) (p : R3) : partialDeriv i (f n) p = 0 := by
    let η : R3 → ℝ := (b n).normed volume
    have h1 := hz (fun w => η (p - w)) (isTest_reflect (hη n) p) (subset_univ _) i
    have hRef (w : R3) : partialDeriv i (fun y => η (p - y)) w = -partialDeriv i η (p - w) := by
      have h := ((hη n).smooth.differentiable (by simp) (p - w)).hasFDerivAt.comp w
        ((hasFDerivAt_const p w).sub (hasFDerivAt_id w))
      change HasFDerivAt (fun y => η (p - y)) _ w at h
      simp [partialDeriv, h.fderiv, η]
    have hZero : (∫ w, η (p - w) • g i w) = 0 :=
      integral_eq_zero_of_ae (hg.mono fun w hw => by simp [hw i])
    simp only [hRef, neg_smul, integral_neg, hZero, neg_zero, neg_eq_zero] at h1
    change partialDeriv i (η ⋆[lsmul ℝ ℝ, volume] z) p = 0
    rw [partialDeriv_convolution (hη n) hfl i, convolution_eq_swap]
    exact h1
  have hConst (n : ℕ) : f n x = f n y := by
    have hSmooth := contDiff_convolution (hη n) hfl
    have hDf (p : R3) : fderiv ℝ (f n) p = fderiv ℝ (fun _ : R3 => f n y) p := by
      ext w
      change fderiv ℝ (f n) p w = fderiv ℝ (Function.const R3 (f n y)) p w
      rw [fderiv_apply_eq_sum, fderiv_const]
      simp [hdf]
    exact congrFun (eq_of_fderiv_eq (hSmooth.differentiable (by simp))
      (differentiable_const _) hDf y rfl) x
  have hB : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim (p : R3) : Tendsto (fun n => f n p) atTop (𝓝 (z p)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hB hCont p
  exact tendsto_nhds_unique (hLim x) ((hLim y).congr fun n => (hConst n).symm)

/-- The density-weighted maximum comparison terminates at the given
zero boundary value of the extended positive difference. -/
theorem weightedSubsolution_eq_zero {Ω : Set R3} {ρ z : R3 → ℝ}
    {g : Fin 3 → R3 → ℝ} (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x)
    (hρI : Integrable ρ) (hCont : Continuous z) (hz : IsLocalH1 univ z g)
    (hz₀ : ∀ᵐ x, 0 ≤ z x) {M : ℝ} (hM : ∀ᵐ x, |z x| ≤ M)
    (hSupport : tsupport z ⊆ Ω) (hWeak : WeightedSubsolution Ω ρ g)
    {x₀ : R3} (hx₀ : z x₀ = 0) :
    z = 0 := by
  have hg := weightedSubsolution_gradient_zero hρ hρ₀ hρI hz hz₀ hM hSupport hWeak
  funext x
  exact (continuous_eq_of_weakGradient_zero hCont hz.weak hg x x₀).trans hx₀

end MolecularGround.Fractional.ReciprocalCrossing
