module
public import MolecularGround.Analysis.PairDoubleCoefficients
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)} {A : PairConeInitial mol D L C}

/-- A rebased pair system admits the second expansion at its attained
globally weakest coefficient rate; the strict record implication is supplied
by the finite prefix itself. -/
theorem EvaluationBasis.exists_secondRemoval (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (hmol : 0 < mol.numNuclei)
    (escape : EscapeExists) (ion : IonAtInfinity) (complete : NoCompleteEscape)
    (levels : OneElectronLevels) (expand : ConeExpansion) :
    ∃ (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C) (slow : Slowest A W),
      Nonempty (SecondExpansion B W slow) := by
  classical
  choose W _ hwitness using B.exists_basisRate
  obtain ⟨_,d₀,hd₀,hd₀eq,hL₀,_,_⟩ :=
    A.weakest_initial_level (W 0) escape ion complete hmol
  obtain ⟨slow⟩ := A.exists_slowest W escape ion complete levels hmol
    (B.strict_record_level hC hm W hwitness expand hd₀ hd₀eq (by linarith))
  exact ⟨W,slow,B.exists_secondExpansion hC hm W hwitness expand hd₀ hd₀eq (by linarith) slow⟩
end PairConeInitial
end MolecularGround
