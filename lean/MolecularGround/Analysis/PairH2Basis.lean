module
public import MolecularGround.Analysis.PairCommonSpan
public import MolecularGround.Analysis.OneElectronWeightedConfig
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

end PairConeInitial
end MolecularGround
