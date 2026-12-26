module
public import MolecularGround.Analysis.ContinuumSharedSlope
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPhysicalSlope_ae_shared_cartesian (θ₀ θ₁ : ℝ→ℝ)
    (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁) (R : ℝ) (hR : 0<R)
    (hleft₀ : ∀ r≤R,θ₀ r=0) (hleft₁ : ∀ r≤R,θ₁ r=0)
    (hangle : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi) :
    ∀ᵐ x : R3,continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖ →
      continuumPhysicalSlope θ₀ ‖x‖=continuumPhysicalSlope θ₁ ‖x‖ := by
  have h := continuumPhysicalSlope_ae_shared θ₀ θ₁ hθ₀ hθ₁ R hR hangle
  rw [ae_restrict_iff' measurableSet_Ioi] at h
  have hRall : ∀ᵐ r : ℝ,continuumMomentRay θ₀ r=continuumMomentRay θ₁ r →
      continuumPhysicalSlope θ₀ r=continuumPhysicalSlope θ₁ r := by
    filter_upwards [h] with r hr he
    by_cases hr' : r≤R
    · rw [continuumPhysicalSlope_inner θ₀ hθ₀ R hleft₀ r hr',continuumPhysicalSlope_inner θ₁ hθ₁ R hleft₁ r hr']
    · exact (hr (lt_of_not_ge hr') he).1
  have hMeas : MeasurableSet {p : ContinuumSphere×ℝ | continuumMomentRay θ₀ p.2=continuumMomentRay θ₁ p.2 →
      continuumPhysicalSlope θ₀ p.2=continuumPhysicalSlope θ₁ p.2} := by
    apply MeasurableSet.imp
    · exact measurableSet_eq_fun ((continuumMomentRay_continuous θ₀ hθ₀.continuous).measurable.comp measurable_snd)
        ((continuumMomentRay_continuous θ₁ hθ₁.continuous).measurable.comp measurable_snd)
    · exact measurableSet_eq_fun ((continuumPhysicalSlope_measurable θ₀ hθ₀).comp measurable_snd)
        ((continuumPhysicalSlope_measurable θ₁ hθ₁).comp measurable_snd)
  have hP : ∀ᵐ p ∂continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ))),
      continuumMomentRay θ₀ p.2=continuumMomentRay θ₁ p.2→
      continuumPhysicalSlope θ₀ p.2=continuumPhysicalSlope θ₁ p.2 := by
    exact (Measure.ae_prod_iff_ae_ae hMeas).2 (Eventually.of_forall fun _=>ae_mono Measure.restrict_le_self hRall)
  rw [←continuumPolarRealRadius_measurePreserving.map_eq,continuumPolarRealRadius_embedding.ae_map_iff] at hP
  have hP' : ∀ᵐ p ∂continuumReducedPolarMeasure,
      continuumMomentRay θ₀ ‖continuumPolarPoint p‖=continuumMomentRay θ₁ ‖continuumPolarPoint p‖ →
        continuumPhysicalSlope θ₀ ‖continuumPolarPoint p‖=continuumPhysicalSlope θ₁ ‖continuumPolarPoint p‖ := by
    filter_upwards [hP] with p hp
    rw [continuumPolarPoint_norm]
    exact hp
  have hAC : continuumPolarMeasure ≪ continuumReducedPolarMeasure := by
    rw [continuumPolarMeasure_density]
    exact withDensity_absolutelyContinuous _ _
  have hFinal := (continuumPolarPoint_measurableEmbedding.ae_map_iff (μ:=continuumPolarMeasure)
    (p:=fun x : R3=>continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖ →
      continuumPhysicalSlope θ₀ ‖x‖=continuumPhysicalSlope θ₁ ‖x‖)).mpr (hP'.filter_mono hAC.ae_le)
  rw [continuumPolarPoint_measurePreserving.map_eq] at hFinal
  exact hFinal

end MolecularGround
