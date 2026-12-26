module
public import MolecularGround.Analysis.PairUnitRecurrence
open MeasureTheory Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- All scalar log coefficient functions are separately
homogeneous of degree zero, including their monomial coordinates. -/
lemma SecondExpansion.shiftedLogPoly_smul (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) (i n : ℕ)
    {X : Config m} (hX : X∈C) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1)))
    {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    E.shiftedLogPoly φ i n (s•X) (t•U)=E.shiftedLogPoly φ i n X U := by
  apply pairLogEval_injective
  intro l₀ l
  unfold shiftedLogPoly
  rw [E.projectedLogPoly_eval φ hφ,E.projectedLogPoly_eval φ hφ]
  apply integral_congr_ae
  filter_upwards with y
  change inner ℂ (φ y) (E.doubleCoeff i n l₀ l (s•X) (t•U) (oneConfig y))=
    inner ℂ (φ y) (E.doubleCoeff i n l₀ l X U (oneConfig y))
  rw [E.doubleCoeff_outer_homogeneous _ _ _ _ hX _ _ hs,
    E.doubleCoeff_inner_homogeneous _ _ _ _ _ hU _ ht]
end PairConeInitial
end MolecularGround
