module
public import MolecularGround.Analysis.PairTransportContinuation
public import MolecularGround.Analysis.PairLevelContinuation
public import MolecularGround.Analysis.PairProjectionDecomposition
public import MolecularGround.Analysis.PairAdmissibleLinearMap
public import MolecularGround.Analysis.PairCharacteristicSumLinear
open Filter Topology MeasureTheory MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Projected characteristic continuation at one order. -/
def SecondExpansion.HasProjectedContinuation (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (i : ℕ) : Prop :=
  let V := (C ×ˢ ({0}ᶜ:Set (Config 1))) ∩ pairNonparallel m
  ∃ F : (Config m×Config 1)×ℝ→ℝ→ℂ,
    IsPairAdmissiblePolynomial V (slow.rate/D) F 0 ∧
    ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F (a,t) τ =
        pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ i n a.1 a.2) t

/-- The required exact projected strictly lower source. This is
separate from the continuation of the unknown order. -/
def SecondExpansion.HasProjectedSourceContinuation (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (i : ℕ) : Prop :=
  let V := (C ×ˢ ({0}ᶜ:Set (Config 1))) ∩ pairNonparallel m
  ∃ G : (Config m×Config 1)×ℝ→ℝ→ℂ,
    IsPairAdmissiblePolynomial V (slow.rate/D) G 0 ∧
    ∃ g : ℕ → Config m×Config 1→PairLogPolynomial,
      (∀ n l₀ l,∀ a∈C ×ˢ ({0}ᶜ:Set (Config 1)),pairLogEval l₀ l (g n a)=
        -(∫ y,inner ℂ (φ y)
          (E.shiftedLower i n l₀ l (pairUnit a.1) (pairUnit a.2) (oneConfig y)))) ∧
      ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
        Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • G (a,t) τ=
          pairCharacteristicSum D slow.rate τ (fun n=>g n a) t

/-- The true eigenstate projection from the true source at that order. -/
theorem SecondExpansion.levelContinuation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) (i : ℕ)
    (hsource : E.HasProjectedSourceContinuation φ i) :
    E.HasProjectedContinuation φ i := by
  obtain ⟨G,hG,g,hge,hGsum⟩ := hsource
  exact E.exists_levelContinuation_of_source hD hC hm levels inverse hφ i G hG g hge hGsum

end PairConeInitial
end MolecularGround
