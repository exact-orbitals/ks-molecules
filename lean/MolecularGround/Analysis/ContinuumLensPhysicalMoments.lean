module
public import MolecularGround.Analysis.ContinuumLensIntegralPatch
public import MolecularGround.Analysis.ContinuumMomentPhysicalAE
open MeasureTheory Set Filter
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLensPhysical_moments_eq
    (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (α β a b R s t : ℝ) (hR : 0 < R) (hRs : R ≤ s) (hst : s ≤ t)
    (ha : a < Real.log s) (hb : Real.log t < b)
    (hθrange₀ : ∀ r∈Icc s t, ∀ᶠ u in 𝓝 r, min 0 β ≤ θ₀ u-α ∧ θ₀ u-α ≤ max 0 β)
    (hθrange₁ : ∀ r∈Icc s t, ∀ᶠ u in 𝓝 r, min 0 β ≤ θ₁ u-α ∧ θ₁ u-α ≤ max 0 β)
    (hLeft : θ₀ s=θ₁ s) (hRight : θ₀ t=θ₁ t)
    (F : ContinuumSphere → ℂ → ℂ)
    (hF : ∀ w, AnalyticOnNhd ℂ (F w) (continuumLogRect a b (min 0 β) (max 0 β)))
    (u₀ u₁ : Lp ℂ 2 (volume : Measure R3)) (C₀ C₁ : ℝ) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hd₀ : Measurable (continuumPhysicalSlope θ₀)) (hd₁ : Measurable (continuumPhysicalSlope θ₁))
    (hB₀ : ∀ r,‖continuumPhysicalSlope θ₀ r‖≤C₀) (hB₁ : ∀ r,‖continuumPhysicalSlope θ₁ r‖≤C₁)
    (hOutside : ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioi R),
      r ∉ Ioc s t → θ₀ r=θ₁ r ∧ continuumPhysicalSlope θ₀ r=continuumPhysicalSlope θ₁ r ∧
      u₀ (r • (w:R3))=u₁ (r • (w:R3)))
    (hInside : ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioc s t),
      u₀ (r • (w:R3))=continuumLensValue θ₀ α (F w) r ∧
      u₁ (r • (w:R3))=continuumLensValue θ₁ α (F w) r) :
    ∀ m : ℕ, 0 < m → ∀ S : Set ContinuumSphere, MeasurableSet S →
    (∫ x,continuumPhysicalSlope θ₀ ‖x‖*u₀ x*continuumMomentPhysicalTail θ₀ m R S x) =
    (∫ x,continuumPhysicalSlope θ₁ ‖x‖*u₁ x*continuumMomentPhysicalTail θ₁ m R S x) := by
  intro m hm S hS
  rw [continuumMomentPhysicalPairing θ₀ m R hR.le S hS u₀,
      continuumMomentPhysicalPairing θ₁ m R hR.le S hS u₁]
  rw [←Measure.prod_restrict,Measure.restrict_univ]
  let μ := continuumSphereMeasure.restrict S
  let : IsFiniteMeasure μ := by unfold μ;infer_instance
  have hW₀ := continuumMomentPhysicalWeighted_memLp u₀ (Lp.stronglyMeasurable u₀).measurable (Lp.memLp u₀) R hR.le
      (continuumPhysicalSlope θ₀) hd₀ C₀ hC₀ hB₀
  have hW₁ := continuumMomentPhysicalWeighted_memLp u₁ (Lp.stronglyMeasurable u₁).measurable (Lp.memLp u₁) R hR.le
      (continuumPhysicalSlope θ₁) hd₁ C₁ hC₁ hB₁
  let f₀ := fun p : ContinuumSphere×ℝ=>continuumPhysicalSlope θ₀ p.2*continuumMomentPhysicalReduced u₀ p/(continuumMomentRay θ₀ p.2)^m
  let f₁ := fun p : ContinuumSphere×ℝ=>continuumPhysicalSlope θ₁ p.2*continuumMomentPhysicalReduced u₁ p/(continuumMomentRay θ₁ p.2)^m
  have hI₀ : Integrable f₀ (μ.prod (volume.restrict (Ioi R))) := by
    apply (continuumMomentAngular_kernel_integrable continuumSphereMeasure θ₀ hθ₀.continuous R hR _ hW₀ m hm).mono_measure
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hI₁ : Integrable f₁ (μ.prod (volume.restrict (Ioi R))) := by
    apply (continuumMomentAngular_kernel_integrable continuumSphereMeasure θ₁ hθ₁.continuous R hR _ hW₁ m hm).mono_measure
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  apply continuumLensIntegral_patch μ R s t hRs hst f₀ f₁ hI₀ hI₁
  · filter_upwards [hOutside.filter_mono (ae_mono Measure.restrict_le_self)] with w hw
    filter_upwards [hw] with r hr hNot
    obtain ⟨hθ,hd,hu⟩ := hr hNot
    unfold f₀ f₁ continuumMomentPhysicalReduced continuumMomentRay
    simp [hθ,hd,hu]
  · filter_upwards [hInside.filter_mono (ae_mono Measure.restrict_le_self)] with w hw
    have hEq₀ : (∫ r in s..t,f₀ (w,r)) =
        ∫ r in s..t,continuumPhysicalSlope θ₀ r*((r:ℂ)*continuumLensValue θ₀ α (F w) r)/(continuumMomentRay θ₀ r)^m := by
      rw [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst]
      apply integral_congr_ae
      filter_upwards [hw] with r hr
      simp [f₀,continuumMomentPhysicalReduced,hr.1]
    have hEq₁ : (∫ r in s..t,f₁ (w,r)) =
        ∫ r in s..t,continuumPhysicalSlope θ₁ r*((r:ℂ)*continuumLensValue θ₁ α (F w) r)/(continuumMomentRay θ₁ r)^m := by
      rw [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst]
      apply integral_congr_ae
      filter_upwards [hw] with r hr
      simp [f₁,continuumMomentPhysicalReduced,hr.2]
    rw [hEq₀,hEq₁]
    exact continuumLensMoment_curve_eq θ₀ θ₁ hθ₀ hθ₁ α β a b s t (hR.trans_le hRs) hst ha hb
      hθrange₀ hθrange₁ hLeft hRight (F w) (hF w) m

end MolecularGround
