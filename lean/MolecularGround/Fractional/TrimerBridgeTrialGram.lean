module

public import MolecularGround.Fractional.TrimerBridgeTrialSites

/-! Site concentration gives a quantitative Gram bound for the actual
normalized exponential trial. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private theorem continuous_bridgeTrialUnit {D : ℝ} (g : EquilateralTrimer D) :
    Continuous (bridgeTrialUnit g) := by
  have hU : Continuous (bridgeTrialNumerator g) := by
    unfold bridgeTrialNumerator
    exact continuous_finsetSum _ fun i _ =>
      (Real.continuous_exp.comp ((continuous_id.dist continuous_const).neg)).smul continuous_const
  exact (hU.norm.inv₀ fun x => norm_ne_zero_iff.mpr (bridgeTrialNumerator_ne_zero g x)).smul hU

/-- The three actual site balls are disjoint when their radii are less
than half the side length. -/
theorem pairwise_disjoint_bridgeSiteBalls {D R : ℝ} (g : EquilateralTrimer D) (hD : 2 * R < D) :
    Pairwise fun i j => Disjoint (Metric.closedBall (g.position i) R) (Metric.closedBall (g.position j) R) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hx hy => ?_
  have h := dist_triangle (g.position i) x (g.position j)
  rw [g.equilateral i j hij, dist_comm (g.position i) x] at h
  exact (not_lt_of_ge (h.trans (add_le_add hx hy))) (by linarith)

/-- If each site mass is at most `M` and the mass outside the three sites
is at most `E`, the normalized exponential trial has the reviewed 1.98
Gram coefficient with explicit finite-D concentration losses. -/
theorem bridgeTrial_weightedGram_le {D R : ℝ} (g : EquilateralTrimer D) (hD : 2 * R < D)
    {ν : R3 → ℝ} (hν : Integrable ν) (hν₀ : ∀ᵐ x, 0 ≤ ν x) {M E : ℝ}
    (hM : ∀ i, (∫ x in Metric.closedBall (g.position i) R, ν x) ≤ M)
    (hE : (∫ x in (⋃ i, Metric.closedBall (g.position i) R)ᶜ, ν x) ≤ E)
    (z : BridgeTrialSpace) (hz : ‖z‖ = 1) :
    (∫ x, ν x * ⟪z, bridgeTrialUnit g x⟫_ℝ ^ 2) ≤
      (198 / 100 : ℝ) * M + (8 * Real.exp (2 * R - D)) * (∫ x, ν x) + E := by
  let A (i : Fin 3) : Set R3 := Metric.closedBall (g.position i) R
  let W := bridgeTrialUnit g
  let b := bridgeTrialSite (49 / 100)
  let q (x : R3) : ℝ := ν x * ⟪z, W x⟫_ℝ ^ 2
  have hW : ∀ x, ‖W x‖ = 1 := norm_bridgeTrialUnit g
  have hb (i : Fin 3) : ‖b i‖ = 1 := by
    have h := inner_bridgeTrialSite (c := 49 / 100) (by norm_num) (by norm_num) i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (b i)]
  have hzW (x : R3) : ⟪z, W x⟫_ℝ ^ 2 ≤ 1 := by
    have ha := abs_real_inner_le_norm z (W x)
    rw [hz, hW, mul_one] at ha
    nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2]
  have hqpos : 0 ≤ᵐ[volume] q := hν₀.mono fun x hx => mul_nonneg hx (sq_nonneg _)
  have hqle : ∀ᵐ x, q x ≤ ν x := hν₀.mono fun x hx => (mul_le_mul_of_nonneg_left (hzW x) hx).trans_eq (mul_one _)
  have hqM : AEStronglyMeasurable q volume := hν.aestronglyMeasurable.mul
    ((continuous_const.inner (continuous_bridgeTrialUnit g)).pow 2).aestronglyMeasurable
  have hq : Integrable q := hν.mono_nonneg hqM hqpos hqle
  have hA (i : Fin 3) : MeasurableSet (A i) := Metric.isClosed_closedBall.measurableSet
  have hAall : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  have hpair : Pairwise (fun i j => Disjoint (A i) (A j)) := pairwise_disjoint_bridgeSiteBalls g hD
  let C := 8 * Real.exp (2 * R - D)
  have hC : 0 ≤ C := by positivity
  have hSite (i : Fin 3) : (∫ x in A i, q x) ≤ (⟪z, b i⟫_ℝ ^ 2 + C) * (∫ x in A i, ν x) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hq.integrableOn (hν.integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_mem (hA i), ae_restrict_of_ae hν₀] with x hx hxn
    have hd := norm_bridgeTrialUnit_sub_site_le g i (Metric.mem_closedBall.mp hx)
    have hs := site_gram_eval_le (hb i) (hW x) hz
    rw [norm_sub_rev] at hs
    change ν x * ⟪z, W x⟫_ℝ ^ 2 ≤ (⟪z, b i⟫_ℝ ^ 2 + C) * ν x
    have hle : ⟪z, W x⟫_ℝ ^ 2 ≤ ⟪z, b i⟫_ℝ ^ 2 + C := by dsimp [W, b, C] at *; linarith
    exact (mul_le_mul_of_nonneg_left hle hxn).trans_eq (mul_comm _ _)
  have hOutside : (∫ x in (⋃ i, A i)ᶜ, q x) ≤ E :=
    (integral_mono_ae hq.integrableOn hν.integrableOn (ae_restrict_of_ae hqle)).trans hE
  have hSitesMass : (∑ i, ∫ x in A i, ν x) ≤ ∫ x, ν x := by
    rw [← integral_iUnion_fintype hA hpair (fun _ => hν.integrableOn)]
    exact setIntegral_le_integral hν hν₀
  have hGram : ∑ i, ⟪z, b i⟫_ℝ ^ 2 ≤ 198 / 100 := by
    have h := bridgeTrial_discreteGram_le (c := 49 / 100) (by norm_num) (by norm_num) z
    rw [hz] at h
    norm_num at h ⊢
    exact h
  have hSites : (∑ i, ∫ x in A i, q x) ≤
      M * (∑ i, ⟪z, b i⟫_ℝ ^ 2) + C * (∑ i, ∫ x in A i, ν x) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hSite i
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    have hB : (∑ i, ⟪z, b i⟫_ℝ ^ 2 * ∫ x in A i, ν x) ≤ M * ∑ i, ⟪z, b i⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hM i) (sq_nonneg _)).trans_eq (mul_comm _ _)
    exact hh.trans (add_le_add hB le_rfl)
  have hM0 : 0 ≤ M := (integral_nonneg_of_ae (ae_restrict_of_ae hν₀) (f := ν)).trans (hM 0)
  change (∫ x, q x) ≤ _
  rw [← integral_add_compl hAall hq, integral_iUnion_fintype hA hpair (fun _ => hq.integrableOn)]
  have h₁ := mul_le_mul_of_nonneg_left hGram hM0
  have h₂ := mul_le_mul_of_nonneg_left hSitesMass hC
  dsimp only [C] at *
  linarith

/-- Concrete site-mass and exponential bounds suffice for the strict
cap-two condition of the physical trial. -/
theorem bridgeTrial_strict_unitGram_cap {D R : ℝ} (g : EquilateralTrimer D) (hD : 2 * R < D)
    {ν : R3 → ℝ} (hν : Integrable ν) (hν₀ : ∀ᵐ x, 0 ≤ ν x)
    (hMass : (∫ x, ν x) ≤ 3)
    (hM : ∀ i, (∫ x in Metric.closedBall (g.position i) R, ν x) ≤ 201 / 200)
    (hE : (∫ x in (⋃ i, Metric.closedBall (g.position i) R)ᶜ, ν x) ≤ 1 / 200)
    (hExp : Real.exp (2 * R - D) ≤ 1 / 10000) (z : BridgeTrialSpace) (hz : ‖z‖ = 1) :
    (∫ x, ν x * ⟪z, bridgeTrialUnit g x⟫_ℝ ^ 2) < 2 := by
  have hh := bridgeTrial_weightedGram_le g hD hν hν₀ hM hE z hz
  have hP := mul_le_mul hExp hMass (integral_nonneg_of_ae hν₀) (by norm_num : (0 : ℝ) ≤ 1 / 10000)
  nlinarith

/-- The quantitative mass bounds give the admissible spatial cap for all
linear probes, including unnormalized and zero probes. -/
theorem bridgeTrial_gram_cap_two {D R : ℝ} (g : EquilateralTrimer D) (hD : 2 * R < D)
    {ν : R3 → ℝ} (hν : Integrable ν) (hν₀ : ∀ᵐ x, 0 ≤ ν x)
    (hMass : (∫ x, ν x) ≤ 3)
    (hM : ∀ i, (∫ x in Metric.closedBall (g.position i) R, ν x) ≤ 201 / 200)
    (hE : (∫ x in (⋃ i, Metric.closedBall (g.position i) R)ᶜ, ν x) ≤ 1 / 200)
    (hExp : Real.exp (2 * R - D) ≤ 1 / 10000) (z : BridgeTrialSpace) :
    (∫ x, ν x * ⟪z, bridgeTrialUnit g x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  let z₁ : BridgeTrialSpace := ‖z‖⁻¹ • z
  have hZ : ‖z₁‖ = 1 := by
    simp only [z₁, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hBound := bridgeTrial_strict_unitGram_cap g hD hν hν₀ hMass hM hE hExp z₁ hZ
  have he : z = ‖z‖ • z₁ := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z).symm
  have hi : (∫ x, ν x * ⟪z, bridgeTrialUnit g x⟫_ℝ ^ 2) =
      ‖z‖ ^ 2 * ∫ x, ν x * ⟪z₁, bridgeTrialUnit g x⟫_ℝ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ν x * ⟪z, bridgeTrialUnit g x⟫_ℝ ^ 2 =
      ‖z‖ ^ 2 * (ν x * ⟪z₁, bridgeTrialUnit g x⟫_ℝ ^ 2)
    conv_lhs => rw [he]
    rw [real_inner_smul_left]
    ring
  rw [hi, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hBound.le (sq_nonneg _)

end MolecularGround.Fractional
