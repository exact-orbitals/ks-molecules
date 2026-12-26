module
public import MolecularGround.Analysis.PairLeadingExplicit
open Filter Topology MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Induction on the order: if the source of lower order can be continued, so can every projection of
the coefficient. It is the sum of the part in the level and the reduced inverse of the source. -/
theorem SecondExpansion.allProjectedContinuation_of_sourceRule (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (hsource : ∀ i : ℕ,
      (∀ k < i,∀ φ : R3→ℂ,MemLp φ 2 volume → E.HasProjectedContinuation φ k) →
      ∀ φ : R3→ℂ,MemLp φ 2 volume → E.HasProjectedSourceContinuation φ i) :
    ∀ i : ℕ,∀ φ : R3→ℂ,MemLp φ 2 volume → E.HasProjectedContinuation φ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero=>exact E.leadingProjectedContinuation hD hC hm levels inverse
    | succ i=>
      have hp : ∀ φ : R3→ℂ,MemLp φ 2 volume → E.HasProjectedContinuation φ i :=
        ih i (by omega)
      have hs : ∀ φ : R3→ℂ,MemLp φ 2 volume → E.HasProjectedSourceContinuation φ i :=
        hsource i (fun k hk=>ih k (by omega))
      have hl : ∀ φ : R3→ℂ,IsBoundState mol (L+1/2*slow.rate^2) φ → E.HasProjectedContinuation φ (i+1) :=
        fun φ hφ=>E.levelContinuation hD hC hm levels inverse hφ (i+1)
          (hsource (i+1) ih φ hφ.memLp)
      exact E.nextProjectionContinuation hD hC hm levels inverse i hp hl hs
end PairConeInitial
end MolecularGround
