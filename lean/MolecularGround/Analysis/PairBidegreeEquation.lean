module
public import MolecularGround.Analysis.PairOuterSplit
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The doubly expanded coefficient with a fixed outer logarithm reference.
Derivatives in either tag coordinate differentiate the corresponding
physical amplitude rather than an arbitrary evaluation parameter. -/
def SecondExpansion.doubleTerm (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
  ∑ a : Fin (A.F j).size, A.termCoordinate j l X a X *
    E.innerTerm ⟨j,a⟩ J l₀ y U

def SecondExpansion.doubleOuterFunction (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) : Config m → ℂ :=
  fun Y=>∑ a : Fin (A.F j).size, A.termCoordinate j l X a Y *
    E.innerTerm ⟨j,a⟩ J l₀ y U

lemma SecondExpansion.doubleTerm_eq (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) :
    E.doubleTerm j J l l₀ X U y =
      A.amplitude j l X • E.reconstructedTerm j J l l₀ X y U := by
  unfold doubleTerm reconstructedTerm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h := show A.termCoordinate j l X a X=A.amplitude j l X • (A.F j).factor l X a by
    simp [termCoordinate,seriesTerm,amplitude]
  rw [h]
  simp [Complex.real_smul]
  ring

lemma SecondExpansion.doubleOuter_tagOperator (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (j J p : ℕ) (l l₀ : ℝ)
    {X : Config m} (hX : X∈C) (U y : Config 1) :
    mol.tagOperator D p (pos y) (E.doubleOuterFunction j J l l₀ X U y) X =
      ∑ a : Fin (A.F j).size, mol.tagOperator D p (pos y) (A.termCoordinate j l X a) X *
        E.innerTerm ⟨j,a⟩ J l₀ y U := by
  unfold doubleOuterFunction
  simp_rw [tagOperator_eq_differential]
  rw [tagDifferential_sum_mul D p _ hC.isOpen hX (fun a _=>A.termCoordinate_smooth hC hm j l X a),
    Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  simp [Complex.real_smul]
  ring

lemma SecondExpansion.outerCross_sum (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) (i : Fin j) :
    (∑ a : Fin (A.F i).size, E.outerCross j J l l₀ X U y i a) =
      (∑ ν : Fin m,multipole (j-i.val-1) (pos X ν) (pos U 0)) •
      (if 0<J then E.doubleTerm i.val (J-1) l l₀ X U y else 0) := by
  unfold outerCross doubleTerm
  split_ifs
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    exact smul_mul_assoc _ _ _
  · simp

lemma SecondExpansion.outerSingle_sum (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) (U y : Config 1) (i : Fin j) :
    (∑ a : Fin (A.F i).size, E.outerSingle j J l l₀ X U y i a) =
      if j-i.val ≤ J then
        mol.tagOperator D (j-i.val) (pos y) (E.doubleOuterFunction i.val (J-(j-i.val)) l l₀ X U y) X
      else 0 := by
  unfold outerSingle
  split_ifs
  · symm
    exact E.doubleOuter_tagOperator hC hm i.val _ _ l l₀ hX U y
  · simp

/-- Coefficient equation in the two nonnegative indices, with the cross-tag
interaction appearing solely at previous second order J−1. This separates
the transport from all staying-coordinate multipoles. -/
theorem SecondExpansion.bidegree_equation (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) {η : Config 1 → ℝ} (hη : IsTest η) :
    ∫ y, ((mol.hamiltonian η y-(L+1/2*slow.rate^2)*η y) • E.doubleTerm j J l l₀ X U y +
      η y • ((∑ s∈Finset.range J, A.amplitude j l X •
        mol.tagOperator slow.rate (J-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U) +
        ((∑ i : Fin j, (∑ ν : Fin m,multipole (j-i.val-1) (pos X ν) (pos U 0)) •
           (if 0<J then E.doubleTerm i.val (J-1) l l₀ X U y else 0)) +
        ∑ i : Fin j, if j-i.val ≤ J then
          mol.tagOperator D (j-i.val) (pos y) (E.doubleOuterFunction i.val (J-(j-i.val)) l l₀ X U y) X else 0)))=0 := by
  have h := E.outerInnerEquation hC hm j J l l₀ hX hU hη
  refine (integral_congr_ae ?_).trans h
  filter_upwards with y
  rw [E.doubleTerm_eq,E.outerSource_split]
  simp_rw [E.outerCross_sum,E.outerSingle_sum hC hm j J l l₀ hX U y]

end PairConeInitial
end MolecularGround
