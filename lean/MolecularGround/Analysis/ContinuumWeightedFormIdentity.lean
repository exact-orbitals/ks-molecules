module

public import MolecularGround.Analysis.ContinuumWeightedDomainTest

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def continuumWeightedPhysicalDensity (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (mol : Molecule) (R : ℝ) (θ τ μ β : ℝ→ℝ) (E : ℂ) (v : H) (x : R3) : ℂ :=
  mol.continuumReducedPhysicalDensity R θ τ E x
    (continuumWeightedTestJet (Real.exp (μ ‖x‖)) (θ ‖x‖) (β ‖x‖) (deriv μ ‖x‖)
      (deriv θ ‖x‖) (deriv β ‖x‖) (continuumDirection x) (fun i => J i v x))
    (fun i => J i v x)

end MolecularGround
