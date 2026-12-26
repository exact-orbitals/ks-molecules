module
public import MolecularGround.Analysis.PairBoundedEndpoint
public import MolecularGround.Analysis.PairLaurentShiftUniform
public import MolecularGround.Analysis.PairQuotientLogMultiplier
public import MolecularGround.Analysis.PairTauGrid
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
open Polynomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local two-log translation of a bounded endpoint polynomial:
the reduced fractional phase is factored out. -/
def twoLogShift {a₀ : E} {K : ℕ} (G : Fin (K+1)→JointLaurentSection E ℂ a₀)
    (a : E) (u τ lam : ℝ) : ℂ :=
  ∑ j,(τ+lam)^j.val • (G j).evalWithLog a u (Real.log u+lam)

end MolecularGround
