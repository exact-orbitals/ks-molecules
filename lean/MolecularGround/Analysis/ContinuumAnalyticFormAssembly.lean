module

public import MolecularGround.Analysis.ContinuumAnalyticMultiplier
public import MolecularGround.Analysis.ContinuumPhysicalForm

open MeasureTheory Filter
open scoped Topology InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite assembly of the exact contour coefficient operators preserves
operator-norm complex differentiability. -/
theorem continuumCoefficientOperator_differentiableAt (J : ContinuumJetIndex → H→L[ℂ] ContinuumL2)
    (A : ℂ → ContinuumBoundedCoefficients) (z : ℂ)
    (hA : ∀ i j,DifferentiableAt ℂ (fun w => (A w).multiplier i j) z) :
    DifferentiableAt ℂ (fun w => continuumCoefficientOperator J (A w)) z := by
  unfold continuumCoefficientOperator
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  have h := hA i j
  fun_prop

/-- The real base form is fixed; the analytic deformation acts only on
its bounded exterior correction. -/
theorem continuumTotalContourForm_differentiableAt (J : ContinuumJetIndex → H→L[ℂ] ContinuumL2)
    (W : H→L[ℂ] ContinuumL2) (E : ℂ) (A : ℂ → ContinuumBoundedCoefficients) (z : ℂ)
    (hA : ∀ i j,DifferentiableAt ℂ (fun w => (A w).multiplier i j) z) :
    DifferentiableAt ℂ (fun w => continuumTotalContourForm J W E (A w)) z := by
  have h := continuumCoefficientOperator_differentiableAt J A z hA
  unfold continuumTotalContourForm
  fun_prop

end MolecularGround
