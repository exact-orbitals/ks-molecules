module
public import MolecularGround.Analysis.ScalarLocalAngular
public import MolecularGround.Analysis.RadialWeight
open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

lemma angularRotation_norm_at {x : E} (hx : x ≠ 0) (i j : ι) :
    angularRotation i j (fun y : E => ‖y‖) x = 0 := by
  rw [angularRotation,partialDeriv_norm hx j,partialDeriv_norm hx i]
  simp only [smul_eq_mul]
  ring

end MolecularGround

namespace MolecularGround
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

end MolecularGround
