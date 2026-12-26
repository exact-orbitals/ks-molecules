module
public import MolecularGround.Analysis.ContinuumRealWarpInterior
public import MolecularGround.Analysis.ContinuumComplexReducedForm
public import MolecularGround.Analysis.ContinuumBilinearFormSymmetry
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumZeroCoefficients : ContinuumBoundedCoefficients where
  value _ _ _ := 0
  bound _ _ := 0
  nonneg _ _ := le_rfl
  measurable _ _ := measurable_const
  norm_le _ _ _ := by simp

theorem continuumZeroCoefficients_operator : continuumCoefficientOperator (H:=ContinuumPhysicalH1) continuumPhysicalH1Jet continuumZeroCoefficients=0 := by
  have hM (i j : ContinuumJetIndex) : continuumZeroCoefficients.multiplier i j=0 := by
    ext f : 1
    apply Lp.ext
    filter_upwards [continuumBoundedMultiplier_ae _ _ _ _ _ f,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure R3))] with x hx hy
    change continuumZeroCoefficients.multiplier i j f x=0*f x at hx
    simp [hx,hy]
  unfold continuumCoefficientOperator
  simp [hM]

end MolecularGround
