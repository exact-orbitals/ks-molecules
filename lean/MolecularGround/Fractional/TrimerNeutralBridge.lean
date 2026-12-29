module

public import MolecularGround.Fractional.TrimerPhysicalMatching
import all MolecularGround.Fractional.TrimerOrthogonalFiber

/-! The neutral density comparison on the middle window, without changing the physical pair. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing AtomicTrial AtomicProfile

theorem middleWindow_subset_matchingBand {D : ℝ} (hD : 64 ≤ D)
    {g : EquilateralTrimer D} (hg : ∀ i, ‖g.position i‖ ≤ D) :
    middleWindow g ⊆ matchingBand g := by
  intro x hx
  obtain ⟨i,hi⟩ := siteDistance_eq g x
  have hd : 0 < D := by linarith
  have hs := log_le_sub_one_of_pos (sqrt_pos.mpr hd)
  rw [log_sqrt hd.le] at hs
  have h8 : 8 ≤ √D := (le_sqrt (by norm_num) hd.le).mpr (by norm_num; exact hD)
  have hl := hx.2 i
  have hu := (window_dist (by linarith : 4 ≤ D) hg hx i).2
  rw [dist_eq_norm_sub,hi] at hl hu
  exact ⟨by nlinarith [sq_sqrt hd.le],by nlinarith⟩

theorem eventually_neutralBridge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ j, ‖g.position j‖ ≤ D) →
      ∀ P : PhysicalPair g, ∀ᵐ x, x ∈ middleWindow g →
        |contactSectorVectorDensity P.neutral x / hydrogenSum g x - 1| ≤ ε := by
  let δ := min (1/12) (ε/36)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨K,A,_,hA,hT⟩ := eventually_accurate
  obtain ⟨C,hC,hdata⟩ := eventually_matching_data A
  obtain ⟨B,hB,hcmp⟩ := eventually_matching_compare hA hC
  filter_upwards [hT,hdata,hcmp,eventually_ge_atTop 64,eventually_shifted_weights hd,
    eventually_taggedCorrection (δ := δ/B) (by positivity)]
    with D hT hdata hcmp hD hs he g hg P
  obtain ⟨T,ht⟩ := hT
  obtain ⟨ρ,hρ,hc,_⟩ := neutralSmoothDensityData P.hn.1
  obtain ⟨F,hF,hf,_⟩ := neutralPhysicalTaggedFiber_continuous P.hn.1 hρ hc
  obtain ⟨v,hv,_,hu⟩ := hcmp g hg P T ht F hF hf
  specialize hu (hdata g hg P T ht v hv F hF hf)
  have ho := T.vacancyFiber_orthonormal g v hv (by linarith)
  filter_upwards [hf,taggedFiber_norm P.neutral] with x hx hn hw
  have hp := hu x (middleWindow_subset_matchingBand hD hg hw)
  have hh := hp.trans (mul_le_mul_of_nonneg_left (he g hg x hw P.neutralRate) hB.le)
  rw [← mul_assoc,mul_div_cancel₀ _ hB.ne'] at hh
  have hdist := window_dist (by linarith : 4 ≤ D) hg hw
  have hsite (i) := (hs g P _ (hdist i).1 (hdist i).2).1
  rw [← hn,← hx]
  exact (neutral_bound g x _ ho (F x) (shiftedSite g P.neutralRate x) hd (min_le_left _ _) hsite hh).trans
    (by linarith [show δ ≤ ε/36 from min_le_right _ _])

theorem centeredBridgeComparison_of_ion
    (hi : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
      (∀ i, ‖g.position i‖ ≤ D) → ∀ P : PhysicalPair g, ∀ᵐ x, x ∈ middleWindow g →
        contactSectorVectorDensity P.ion x ≤ C * hydrogenSum g x) :
    CenteredBridgeComparison := by
  obtain ⟨C,hC,h⟩ := hi
  refine ⟨C,hC,fun ε hε => ?_⟩
  filter_upwards [eventually_neutralBridge hε,h] with D hn hi g hg P
  filter_upwards [hn g hg P,hi g hg P] with x hx hy hw
  exact ⟨hx hw,hy hw⟩

end MolecularGround.Fractional.Trimer
