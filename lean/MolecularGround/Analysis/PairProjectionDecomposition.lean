module
public import MolecularGround.Analysis.PairAllOrderGrowth
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Each projection of the next coefficient is the sum of the part in the level and the pairing of the
transport and the lower source with the reduced inverse of the test function. -/
theorem SecondExpansion.exists_projectionDecomposition (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (i : ℕ) (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    ∃ N : ℕ,∃ a : Fin N→R3→ℂ,
      (∀ j,IsBoundState mol (L+1/2*slow.rate^2) (a j)) ∧
      ∃ ψ : R3→ℂ,MemLp ψ 2 volume ∧
      ∃ p : ℕ → Config m×Config 1→PairLogPolynomial,
        PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) p ∧
        (∀ n l₀ l x,x∈C ×ˢ ({0}ᶜ:Set (Config 1)) →
          pairLogEval l₀ l (p n x)=∫ y,inner ℂ (ψ y)
            (E.shiftedLower i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y))) ∧
        ∀ n x,x∈C ×ˢ ({0}ᶜ:Set (Config 1)) →
          E.shiftedLogPoly φ (i+1) n x.1 x.2 =
          (∑ j : Fin N,MvPolynomial.C (∫ y,inner ℂ (φ y) (a j y))*E.shiftedLogPoly (a j) (i+1) n x.1 x.2)-
            (E.shiftedTransportPoly ψ i n (pairUnit x.1) (pairUnit x.2)+p n x) := by
  obtain ⟨t,ht,h⟩ := E.exists_coordinateLogExpansion hC hm levels inverse
  choose K w hw hcoord using h
  have hlower := E.shiftedLower_growth_representation hC hm K w hcoord ht hw i
    (fun k hk a=>E.allOrderGrowth hD hC hm levels inverse k (w k a) ((hw k a).memLp ht.le))
  exact E.exists_projectionDecomposition_of_lower hD hC hm levels inverse i (by positivity) hlower φ hφ

end PairConeInitial
end MolecularGround
