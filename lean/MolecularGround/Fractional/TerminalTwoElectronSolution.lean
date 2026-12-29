module

public import MolecularGround.Fractional.PairSecondExpansionAtDensityZero
public import MolecularGround.Analysis.PairGlobalSolution
public import MolecularGround.Proofs.ReducedInverse

/-! The terminal two-electron producer with complete escape excluded only for
vanishing localized pairs. -/

public section

namespace MolecularGround.Fractional

/-- The exact two-electron terminal producer follows with complete escape
excluded only at a zero of a localized pair. -/
theorem singleFromTwo_of_pairZero (complete : NoCompleteEscapeAtPairZero) : SingleFromTwo := by
  intro mol hmol n m E D Ψ e C h hz he
  obtain ⟨A, B, W, slow, ⟨second⟩⟩ := exists_secondExpansion_of_twoStayAtZero hmol complete h hz he
  exact ⟨_, slow.level_neg, second.hasSingleSolution he.rate_pos he.cone he.leaving_pos
    (oneElectronLevels localCompactness) (reducedInverse localCompactness)⟩

end MolecularGround.Fractional
