module
public import MolecularGround.Analysis.ContinuumWeightedInnerReal

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def continuumMatrixResolvent (A : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (f g : ContinuumL2) : ℂ :=
  continuumMatrixBilinear g (continuumPhysicalH1Jet none
    (Ring.inverse A ((continuumPhysicalH1Jet none).adjoint f)))

theorem continuumMatrixResolvent_apply (A : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (f g : ContinuumL2) :
    continuumMatrixResolvent A f g =
      ∫ x,g x*continuumPhysicalH1Jet none (Ring.inverse A ((continuumPhysicalH1Jet none).adjoint f)) x := rfl

theorem continuumMatrixResolvent_analytic {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1}
    (hA : AnalyticOnNhd ℂ A U) (hUnit : ∀ z∈U,IsUnit (A z))
    {f g : ℂ → ContinuumL2} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z=>continuumMatrixResolvent (A z) (f z) (g z)) U := by
  unfold continuumMatrixResolvent
  apply continuumMatrixBilinear_analytic hU hg
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hinv := (differentiableAt_inverse (hUnit z hz)).comp z (hA z hz).differentiableAt
  have hsrc := ((continuumPhysicalH1Jet none).adjoint.differentiableAt).comp z (hf z hz).differentiableAt
  have hsol := hinv.clm_apply hsrc
  exact ((continuumPhysicalH1Jet none).differentiableAt.comp z hsol).differentiableWithinAt

end MolecularGround
