module
public import MolecularGround.Analysis.ContinuumMatrixAnalytic
open MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
def continuumL2FormSolution (T : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1) (g : ContinuumL2) : ContinuumL2 :=
  continuumPhysicalH1Jet none (Ring.inverse T ((continuumPhysicalH1Jet none).adjoint g))

theorem continuumMatrixResolvent_solution (T : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1) (f g : ContinuumL2) :
    continuumMatrixResolvent T f g=continuumMatrixBilinear g (continuumL2FormSolution T f) := rfl


end MolecularGround
