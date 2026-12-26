module
public import MolecularGround.Analysis.PairGlobalSolution
@[expose] public noncomputable section
namespace MolecularGround

/-- **Two electrons stay.** The two expansions, first of the electrons that leave and then of one more
electron, give a single solution. -/
theorem singleFromTwo (escape : EscapeExists) (ion : IonAtInfinity)
    (complete : NoCompleteEscape) (levels : OneElectronLevels) (inverse : ReducedInverse)
    (expand : ConeExpansion) : SingleFromTwo := by
  intro mol hmol n m E D Ψ e C h hz he
  obtain ⟨A⟩ := exists_pairConeInitial escape ion expand h hz he
  obtain ⟨A',hA',hre⟩ := A.exists_rebase he.cone
  obtain ⟨B⟩ := PairConeInitial.EvaluationBasis.exists_of_evaluations (A:=A') (by
    intro j a
    obtain ⟨l,X,hX,hEq,hd⟩ := hA' j a
    exact ⟨l,X,hX,hEq.trans (hre j l X hX).symm,hd⟩)
  obtain ⟨W,slow,⟨S⟩⟩ := B.exists_secondRemoval he.cone he.leaving_pos hmol escape ion complete levels expand
  exact ⟨_,slow.level_neg,S.hasSingleSolution he.rate_pos he.cone he.leaving_pos levels inverse⟩

end MolecularGround
