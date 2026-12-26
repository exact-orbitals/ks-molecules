module
public import MolecularGround.Analysis.ContinuumRealWarpCore
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumRealWarpTheta (θ : ℝ→ℝ) (σ : ℝ) (r : ℝ) : ℂ := -(σ:ℂ)*Complex.I*(θ r:ℂ)
def continuumRealWarpTau (θ : ℝ→ℝ) (σ : ℝ) (r : ℝ) : ℂ := -(σ:ℂ)*Complex.I*((r*deriv θ r:ℝ):ℂ)

end MolecularGround
