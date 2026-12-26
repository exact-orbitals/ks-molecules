module
public import MolecularGround.Analysis.PairTransportFirstOrder
open MeasureTheory Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Vanishing before either first nonzero index holds simultaneously in both
direction and logarithm variables, so local tag differentiation preserves it. -/
lemma SecondExpansion.innerTerm_zero (E : SecondExpansion B W slow)
    (i : A.FullIndex) (J : ℕ) (h : i.1 < slow.index ∨ J < slow.index) :
    ∀ᵐ y : Config 1, ∀ l₀ U, U∈({0}ᶜ:Set (Config 1)) → E.innerTerm i J l₀ y U=0 := by
  have hz : (E.F i J).IsZeroOn ({0}ᶜ:Set (Config 1)) := h.elim (fun hi=>E.grade_zero i hi J)
    (fun hJ=>E.order_zero J hJ i)
  filter_upwards [hz.ae_forall] with y hy l₀ U hU
  rw [E.innerTerm_at,hy _ _ hU,smul_zero]

lemma SecondExpansion.doubleTerm_zero (E : SecondExpansion B W slow)
    (j J : ℕ) (h : j < slow.index ∨ J < slow.index) :
    ∀ᵐ y : Config 1, ∀ l l₀ X U, U∈({0}ᶜ:Set (Config 1)) →
      E.doubleTerm j J l l₀ X U y=0 := by
  have hz := ae_all_iff.2 (fun a : Fin (A.F j).size => E.innerTerm_zero ⟨j,a⟩ J h)
  filter_upwards [hz] with y hy l l₀ X U hU
  simp [doubleTerm,fun a=>hy a l₀ U hU]

lemma SecondExpansion.innerOperator_zero (E : SecondExpansion B W slow)
    (j J p : ℕ) (h : j < slow.index ∨ J < slow.index)
    (l l₀ : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1,
      mol.tagOperator slow.rate p (pos y) (E.reconstructedTerm j J l l₀ X y) U=0 := by
  have hz := ae_all_iff.2 (fun a : Fin (A.F j).size => E.innerTerm_zero ⟨j,a⟩ J h)
  filter_upwards [hz] with y hy
  apply tagOperator_eq_zero
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hU] with V hV
  simp [reconstructedTerm,fun a=>hy a l₀ V hV]

lemma SecondExpansion.outerOperator_zero (E : SecondExpansion B W slow)
    (j J p : ℕ) (h : j < slow.index ∨ J < slow.index)
    (l l₀ : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1,
      mol.tagOperator D p (pos y) (E.doubleOuterFunction j J l l₀ X U y) X=0 := by
  have hz := ae_all_iff.2 (fun a : Fin (A.F j).size => E.innerTerm_zero ⟨j,a⟩ J h)
  filter_upwards [hz] with y hy
  apply tagOperator_eq_zero
  filter_upwards with Y
  simp [doubleOuterFunction,fun a=>hy a l₀ U hU]

end PairConeInitial
end MolecularGround
