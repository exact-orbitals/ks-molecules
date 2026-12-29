module

public import MolecularGround.Fractional.TrimerSiteConcentration
public import MolecularGround.Fractional.TrimerPhysicalMixture
public import MolecularGround.Fractional.TrimerBridgeTrialGram

/-! Physical mixture masses and the strict cap for the normalized bridge trial. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.PhysicalPair

variable {D t : ℝ} {g : EquilateralTrimer D}

lemma region_le (P : PhysicalPair g) (ht : 0 ≤ t) {A : Set R3} (hA : MeasurableSet A) :
    ∫ x in A, P.density t x ≤ P.neutral.electronsIn A + 2*t := by
  have hi : P.ion.electronsIn A ≤ 2 := by
    rw [← setIntegral_contactSectorVectorDensity P.ion hA]
    refine (setIntegral_le_integral (contactSectorVectorDensity_integrable _)
      (ae_of_all _ (contactSectorVectorDensity_nonneg _))).trans ?_
    rw [integral_contactSectorVectorDensity _ P.hi.1.1]
    norm_num
  rw [P.region t hA]
  nlinarith [P.neutral.electronsIn_nonneg A]

/-- First choose a large radius and then a separation threshold.
The mixing interval is independent of both. -/
theorem eventually_sites {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (P : PhysicalPair g) (t : ℝ), 0 ≤ t → t ≤ ε/20 →
      (∫ x in (⋃ i, Metric.closedBall (g.position i) R)ᶜ, P.density t x) ≤ ε ∧
      ∀ i, |(∫ x in Metric.closedBall (g.position i) R, P.density t x) - 1| ≤ ε := by
  filter_upwards [eventually_neutral_sites (ε := ε/10) (by positivity)] with R hR
  filter_upwards [hR,eventually_gt_atTop (2*R)] with D h hD g P t ht ht'
  obtain ⟨he,hs⟩ := h g _ P.hn.1
  let A (i : Fin 3) := Metric.closedBall (g.position i) R
  have hA (i) : MeasurableSet (A i) := measurableSet_closedBall
  have hm := MeasurableSet.iUnion hA
  have he' := P.region_le ht hm.compl
  let m (i : Fin 3) := ∫ x in A i, P.density t x
  have hu (i) : m i ≤ 1+ε/5 := by
    exact (P.region_le ht (hA i)).trans (by linarith [hs i])
  have he'' : (∫ x in (⋃ i, A i)ᶜ, P.density t x) ≤ ε/5 :=
    he'.trans (by unfold A; linarith)
  refine ⟨he''.trans (by linarith),fun i => abs_le.mpr ⟨?_,sub_le_iff_le_add.mpr
    ((hu i).trans (by linarith))⟩⟩
  have hsum := P.mass t
  rw [← integral_add_compl hm (P.integrable t),
    integral_iUnion_fintype hA (pairwise_disjoint_bridgeSiteBalls g hD)
      (fun _ => (P.integrable t).integrableOn)] at hsum
  change (∑ j, m j) + _ = _ at hsum
  rw [Fin.sum_univ_three] at hsum
  change -ε ≤ m i - 1
  fin_cases i <;> norm_num <;> linarith [hu 0,hu 1,hu 2]

/-- No density or site hypotheses remain in the spatial cap. -/
theorem eventually_trial_cap :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g)
      (t : ℝ), 0 ≤ t → t ≤ 1/4000 →
      (∀ z : BridgeTrialSpace, (∫ x, P.density t x * ⟪z, bridgeTrialUnit g x⟫_ℝ ^ 2)
        ≤ 2 * ‖z‖ ^ 2) ∧
      ∀ z : BridgeTrialSpace, ‖z‖ = 1 →
        (∫ x, P.density t x * ⟪z, bridgeTrialUnit g x⟫_ℝ ^ 2) < 2 := by
  obtain ⟨R,hR⟩ := (eventually_sites (ε := 1/200) (by norm_num)).exists
  filter_upwards [hR,eventually_gt_atTop (2*R),
    eventually_ge_atTop (2*R - Real.log (1/10000))] with D h hD hD' g P t ht ht'
  obtain ⟨he,hu⟩ := h g P t ht (by linarith)
  have hm : (∫ x, P.density t x) ≤ 3 := by rw [P.mass];linarith
  have hs (i : Fin 3) : (∫ x in Metric.closedBall (g.position i) R, P.density t x) ≤ 201/200 :=
    by linarith [(abs_le.mp (hu i)).2]
  have hp : ∀ᵐ x, 0 ≤ P.density t x := ae_of_all _ (P.nonneg ht (by linarith))
  have hx : Real.exp (2*R-D) ≤ 1/10000 := (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith)
  exact ⟨bridgeTrial_gram_cap_two g hD (P.integrable t) hp hm hs he hx,
    bridgeTrial_strict_unitGram_cap g hD (P.integrable t) hp hm hs he hx⟩

end MolecularGround.Fractional.Trimer.PhysicalPair
