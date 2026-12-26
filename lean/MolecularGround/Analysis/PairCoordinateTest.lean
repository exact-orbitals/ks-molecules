module
public import MolecularGround.Analysis.PairCoordinateLogExpansion
public import MolecularGround.Analysis.PairLogEvaluation
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Arbitrary spectator tests of log coefficients are fixed
linear combinations of the common coordinates, as polynomial identities.
This transfers log degree and all angular-word bounds without requiring
a uniform estimate in the test vector. -/
theorem SecondExpansion.shiftedLogPoly_coordinates (E : SecondExpansion B W slow)
    (i n : ℕ) {K : ℕ} (w : Fin K → R3 → ℂ)
    (hw : ∀ a,MemLp (w a) 2 volume)
    (φ : R3 → ℂ) (hφ : MemLp φ 2 volume)
    (X : Config m) (U : Config 1)
    (hcoord : ∀ l₀ l, (E.doubleCoeff i n l₀ l X U ∘ oneConfig)=ᵐ[volume]
      fun y=>∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w a) i n X U) • w a y) :
    E.shiftedLogPoly φ i n X U =
      ∑ a,(∫ y,inner ℂ (φ y) (w a y)) • E.shiftedLogPoly (w a) i n X U := by
  apply pairLogEval_injective
  intro l₀ l
  rw [shiftedLogPoly,E.projectedLogPoly_eval _ hφ]
  have he : (∫ y,inner ℂ (φ y) (E.rawCoeff (slow.index+n) (slow.index+i) l l₀ X U (oneConfig y))) =
      ∫ y,inner ℂ (φ y) (∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w a) i n X U)*w a y) := by
    apply integral_congr_ae
    filter_upwards [hcoord l₀ l] with y hy
    exact congrArg (inner ℂ (φ y)) hy
  rw [he,integral_complex_inner_sum Finset.univ φ hφ w (fun a _=>hw a)]
  simp only [pairLogEval,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]
  exact Finset.sum_congr rfl fun a _=>mul_comm _ _

end PairConeInitial
end MolecularGround
