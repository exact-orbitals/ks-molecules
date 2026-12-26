module
public import MolecularGround.Analysis.ContinuumMomentCumulative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Topology.DiscreteSubset
open MeasureTheory Set Complex Filter Topology TopologicalSpace
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMoment_ae_accPt (S : Set ℝ) : ∀ᵐ x : ℝ,x∈S → AccPt x (𝓟 S) := by
  let T := {x ∈ S | ¬AccPt x (𝓟 S)}
  have hd : IsDiscrete T := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    have h : 𝓝[≠] x ⊓ 𝓟 S = ⊥ := by
      have hn := hx.2
      unfold AccPt at hn
      exact not_neBot.mp hn
    apply bot_unique
    rw [←h]
    exact inf_le_inf_left _ (principal_mono.mpr (fun _ hy=>hy.1))
  let : DiscreteTopology T := hd.to_subtype
  have hc : T.Countable := countable_coe_iff.mp (separableSpace_iff_countable.mp inferInstance)
  rw [ae_iff]
  convert hc.measure_zero volume using 1
  congr 1
  ext x
  simp only [T,mem_ofPred_eq,not_imp]

theorem continuumMoment_ae_eq_shared (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁)
    (w₀ w₁ : ℝ → ℂ) (R : ℝ) (hR : 0<R) (hθ : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioi R))) (hw₁ : MemLp w₁ 2 (volume.restrict (Ioi R)))
    (hMom : ∀ m : ℕ,0 < m → (∫ r in Ioi R,w₀ r/(continuumMomentRay θ₀ r)^m)=(∫ r in Ioi R,w₁ r/(continuumMomentRay θ₁ r)^m)) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi R),continuumMomentRay θ₀ r=continuumMomentRay θ₁ r → w₀ r=w₁ r := by
  let S := {r : ℝ | R<r ∧ continuumMomentRay θ₀ r=continuumMomentRay θ₁ r}
  let u₀ := (Ioi R).indicator w₀
  let u₁ := (Ioi R).indicator w₁
  let H₀ := fun r => ∫ t in R..r,u₀ t
  let H₁ := fun r => ∫ t in R..r,u₁ t
  have hu₀ : MemLp u₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hw₀
  have hu₁ : MemLp u₁ 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hw₁
  have hd₀ := LocallyIntegrable.ae_hasDerivAt_integral (hu₀.locallyIntegrable (by norm_num))
  have hd₁ := LocallyIntegrable.ae_hasDerivAt_integral (hu₁.locallyIntegrable (by norm_num))
  have hH : ∀ r∈S,H₀ r=H₁ r := by
    intro r hr
    have h := continuumMoment_cumulative_eq θ₀ θ₁ hθ₀ hθ₁ w₀ w₁ R hR hθ hw₀ hw₁ hMom r hr.1.le hr.2
    unfold H₀ H₁
    rw [intervalIntegral.integral_of_le hr.1.le,intervalIntegral.integral_of_le hr.1.le]
    have h₀ : (∫ t in Ioc R r,u₀ t)=∫ t in Ioo R r,w₀ t := by
      rw [integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact indicator_of_mem ht.1 _
    have h₁ : (∫ t in Ioc R r,u₁ t)=∫ t in Ioo R r,w₁ t := by
      rw [integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact indicator_of_mem ht.1 _
    rw [h₀,h₁,h]
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hd₀,hd₁,continuumMoment_ae_accPt S] with r d₀ d₁ ha hr hShare
  have hrS : r∈S := ⟨hr,hShare⟩
  have hU : UniqueDiffWithinAt ℝ S r := uniqueDiffWithinAt_iff_accPt.mpr (ha hrS)
  have p₀ : HasDerivWithinAt H₀ (u₀ r) S r := (d₀ R).hasDerivWithinAt
  have p₁ : HasDerivWithinAt H₀ (u₁ r) S r := (d₁ R).hasDerivWithinAt.congr hH (hH r hrS)
  have he := (p₀.derivWithin hU).symm.trans (p₁.derivWithin hU)
  simpa [u₀,u₁,indicator_of_mem hr] using he

end MolecularGround
