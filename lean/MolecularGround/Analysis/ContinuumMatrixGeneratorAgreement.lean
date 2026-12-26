module
public import MolecularGround.Analysis.ContinuumSharedSlope
public import MolecularGround.Analysis.ContinuumMatrixSolution
public import MolecularGround.Analysis.ContinuumMatrixInnerAgreement
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMatrixTest_pair_agreement (θ₀ θ₁ : ℝ→ℝ)
    (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (B R Smax : ℝ) (hR : 0<R) (hB : 0≤B) (hSmax : 0≤Smax)
    (hθB₀ : ∀ r,|θ₀ r|≤B) (hθB₁ : ∀ r,|θ₁ r|≤B)
    (hτ₀ : ∀ r,|r*deriv θ₀ r|≤Smax) (hτ₁ : ∀ r,|r*deriv θ₁ r|≤Smax)
    (hleft₀ : ∀ r≤R,θ₀ r=0) (hleft₁ : ∀ r≤R,θ₁ r=0)
    (hangle : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (u₀ u₁ : ContinuumL2)
    (hEq : ∀ j : ContinuumTestIndex R,
      continuumMatrixBilinear ((continuumTestSource θ₀ hθ₀ B Smax R hR hB hSmax hθB₀ hτ₀ hleft₀ j).distorted 1) u₀=
      continuumMatrixBilinear ((continuumTestSource θ₁ hθ₁ B Smax R hR hB hSmax hθB₁ hτ₁ hleft₁ j).distorted 1) u₁) :
    ∀ᵐ x : R3, continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖ → u₀ x=u₁ x := by
  have hIn := continuumMatrixInnerAgreement u₀ u₁ R (fun f hf=>hEq (.inner f hf))
  have hOut := continuumMomentPhysical_ae_eq_shared_of_pairings θ₀ θ₁ hθ₀.continuous hθ₁.continuous
    u₀ u₁ R hR hangle (continuumPhysicalSlope θ₀) (continuumPhysicalSlope θ₁)
    (continuumPhysicalSlope_measurable θ₀ hθ₀) (continuumPhysicalSlope_measurable θ₁ hθ₁)
    (1+Smax) (1+Smax) (by positivity) (by positivity) (continuumPhysicalSlope_bound θ₀ Smax hτ₀) (continuumPhysicalSlope_bound θ₁ Smax hτ₁)
    (continuumPhysicalSlope_ae_shared θ₀ θ₁ hθ₀ hθ₁ R hR hangle) (by
      intro m hm S hS
      let f₀ := continuumAnalyticTailSource θ₀ hθ₀ B Smax R hR hB hSmax hθB₀ hτ₀ hleft₀ m hm S hS
      let f₁ := continuumAnalyticTailSource θ₁ hθ₁ B Smax R hR hB hSmax hθB₁ hτ₁ hleft₁ m hm S hS
      have h := hEq (.tail m hm S hS)
      change continuumMatrixBilinear (f₀.distorted 1) u₀=continuumMatrixBilinear (f₁.distorted 1) u₁ at h
      rw [continuumMatrixBilinear_apply,continuumMatrixBilinear_apply] at h
      have he₀ : (∫ x,continuumPhysicalSlope θ₀ ‖x‖*u₀ x*continuumMomentPhysicalTail θ₀ m R S x)=
          ∫ x,f₀.distorted 1 x*u₀ x := by
        apply integral_congr_ae
        filter_upwards [continuumAnalyticTailSource_contour θ₀ hθ₀ B Smax R hR hB hSmax hθB₀ hτ₀ hleft₀ m hm S hS 1] with x hx
        change f₀.distorted (1:ℂ) x=continuumDistortionQPFactor θ₀ (fun r=>r*deriv θ₀ r) 1 x*
          continuumMomentPhysicalTail (fun r=>1*θ₀ r) m R S x at hx
        rw [hx,continuumPhysicalSlope_sourceFactor,show (fun r=>1*θ₀ r)=θ₀ by funext r;rw [one_mul]]
        ring
      have he₁ : (∫ x,continuumPhysicalSlope θ₁ ‖x‖*u₁ x*continuumMomentPhysicalTail θ₁ m R S x)=
          ∫ x,f₁.distorted 1 x*u₁ x := by
        apply integral_congr_ae
        filter_upwards [continuumAnalyticTailSource_contour θ₁ hθ₁ B Smax R hR hB hSmax hθB₁ hτ₁ hleft₁ m hm S hS 1] with x hx
        change f₁.distorted (1:ℂ) x=continuumDistortionQPFactor θ₁ (fun r=>r*deriv θ₁ r) 1 x*
          continuumMomentPhysicalTail (fun r=>1*θ₁ r) m R S x at hx
        rw [hx,continuumPhysicalSlope_sourceFactor,show (fun r=>1*θ₁ r)=θ₁ by funext r;rw [one_mul]]
        ring
      exact he₀.trans (h.trans he₁.symm))
  filter_upwards [hIn,hOut] with x hi ho hShare
  by_cases hr : ‖x‖≤R
  · exact hi hr
  · exact ho (lt_of_not_ge hr) hShare

end MolecularGround
