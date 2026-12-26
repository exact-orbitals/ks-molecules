module
public import MolecularGround.Analysis.ContinuumContourCommonSource
public import MolecularGround.Analysis.ContinuumThresholdGeneratorSource
public import MolecularGround.Analysis.ContinuumLensTransfer
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMatrixTest_tail_pairing (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (B R Smax : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B) (hSmax : 0 ≤ Smax) (hθB : ∀ r,|θ r| ≤ B)
    (hτ : ∀ r,|r*deriv θ r| ≤ Smax) (hleft : ∀ r ≤ R,θ r=0) (u : ContinuumL2)
    (m : ℕ) (hm : 0 < m) (S : Set ContinuumSphere) (hS : MeasurableSet S) :
    (∫ x,continuumPhysicalSlope θ ‖x‖*u x*continuumMomentPhysicalTail θ m R S x)=
      continuumMatrixBilinear ((continuumTestSource θ hθ B Smax R hR hB hSmax hθB hτ hleft (.tail m hm S hS)).distorted 1) u := by
  let f := continuumAnalyticTailSource θ hθ B Smax R hR hB hSmax hθB hτ hleft m hm S hS
  change _=continuumMatrixBilinear (f.distorted 1) u
  rw [continuumMatrixBilinear_apply]
  apply integral_congr_ae
  filter_upwards [continuumAnalyticTailSource_contour θ hθ B Smax R hR hB hSmax hθB hτ hleft m hm S hS 1] with x hx
  change f.distorted (1:ℂ) x=continuumDistortionQPFactor θ (fun r=>r*deriv θ r) 1 x*
    continuumMomentPhysicalTail (fun r=>1*θ r) m R S x at hx
  rw [hx,continuumPhysicalSlope_sourceFactor,show (fun r=>1*θ r)=θ by funext r;rw [one_mul]]
  ring

end MolecularGround
