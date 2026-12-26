module
public import MolecularGround.Analysis.PairOuterSource
open MeasureTheory Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The outer source splits into the interaction with the newly departing
electron and the one-electron outer multipole plus differential operator.
The interaction with the second tag is exactly the top homogeneous degree. -/
lemma Molecule_pairMultipoleDegree_split (mol : Molecule) {m : ℕ} (h k : ℕ)
    (X : Config m) (U y : Config 1) :
    mol.pairMultipoleDegree h k X U y =
      (if k=h then ∑ i : Fin m,multipole h (pos X i) (pos U 0) else 0) +
      (if k=0 then mol.tagMultipole h X (pos y) else 0) := by
  unfold Molecule.pairMultipoleDegree Molecule.tagMultipole
  simp [Fin.sum_univ_one]

def SecondExpansion.outerCross (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1)
    (i : Fin j) (a : Fin (A.F i).size) : ℂ :=
  (∑ ν : Fin m,multipole (j-i.val-1) (pos X ν) (pos U 0)) •
    A.termCoordinate i.val l X a X *
      (if 0<J then E.innerTerm ⟨i.val,a⟩ (J-1) l₀ y U else 0)

def SecondExpansion.outerSingle (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1)
    (i : Fin j) (a : Fin (A.F i).size) : ℂ :=
  mol.tagOperator D (j-i.val) (pos y) (A.termCoordinate i.val l X a) X *
    (if j-i.val ≤ J then E.innerTerm ⟨i.val,a⟩ (J-(j-i.val)) l₀ y U else 0)

/-- Exact bidegree reindex: every cross term lowers the second order by one;
all remaining terms lower it by their ordinary outer multipole order.
This is the algebra behind the total-degree grouping. -/
theorem SecondExpansion.outerSource_split (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) :
    (∑ i : A.RelationIndex j,E.outerSourceTerm j J l l₀ X U y i) =
      (∑ i : Fin j, ∑ a : Fin (A.F i).size, E.outerCross j J l l₀ X U y i a) +
      (∑ i : Fin j, ∑ a : Fin (A.F i).size, E.outerSingle j J l l₀ X U y i a) := by
  classical
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  unfold outerSourceTerm outerCross outerSingle
  simp only [Molecule_pairMultipoleDegree_split,add_smul,add_mul,Finset.sum_add_distrib]
  let P := j-i.val
  have hP : 0<P := Nat.sub_pos_of_lt i.isLt
  let kmax : Fin P := ⟨P-1,by omega⟩
  let kzero : Fin P := ⟨0,hP⟩
  -- Fold the two degree-zero occurrences before selecting the two surviving indices.
  have hcross : ∑ k : Fin P,
      ((if k.val=P-1 then ∑ ν : Fin m,multipole (P-1) (pos X ν) (pos U 0) else 0) •
          A.termCoordinate i.val l X a X) * E.alignedTerm j J l₀ U y ⟨i,a,k⟩ =
      (∑ ν : Fin m,multipole (P-1) (pos X ν) (pos U 0)) • A.termCoordinate i.val l X a X *
        (if 0<J then E.innerTerm ⟨i.val,a⟩ (J-1) l₀ y U else 0) := by
    rw [Finset.sum_eq_single kmax]
    · have hkmax : i.val+J+kmax.val-j=J-1 := by dsimp [kmax,P]; omega
      have hcondition : j ≤ i.val+J+kmax.val ↔ 0<J := by dsimp [kmax,P]; omega
      rw [if_pos rfl]
      simp only [alignedTerm,hcondition,hkmax]
    · intro k hk hne
      rw [if_neg (show k.val≠P-1 by intro h; apply hne; exact Fin.ext h),zero_smul,zero_mul]
    · simp
  have hsingle : ∑ k : Fin P,
      (((if k.val=0 then mol.tagMultipole (P-1) X (pos y) else 0) • A.termCoordinate i.val l X a X) +
        if k.val=0 then tagDifferential D P (A.termCoordinate i.val l X a) X else 0) *
          E.alignedTerm j J l₀ U y ⟨i,a,k⟩ =
        mol.tagOperator D P (pos y) (A.termCoordinate i.val l X a) X *
          (if P ≤ J then E.innerTerm ⟨i.val,a⟩ (J-P) l₀ y U else 0) := by
    rw [Finset.sum_eq_single kzero]
    · have hkzero : i.val+J+kzero.val-j=J-P := by dsimp [kzero,P]; omega
      have hcondition : j ≤ i.val+J+kzero.val ↔ P ≤ J := by dsimp [kzero,P]; omega
      simp only [kzero,Fin.val_mk,if_true]
      rw [←tagOperator_eq_differential]
      simp only [alignedTerm,Fin.val_mk]
      have he : i.val+J-j=J-P := by dsimp [P]; omega
      by_cases hJ : P ≤ J
      · have hj : j ≤ i.val+J := by dsimp [P] at hJ; omega
        simp [hj,hJ,he]
      · have hj : ¬j ≤ i.val+J := by dsimp [P] at hJ; omega
        simp [hj,hJ]
    · intro k hk hne
      have hk' : k.val≠0 := fun h=>hne (Fin.ext h)
      simp [hk']
    · simp
  have hfac : (∑ k : Fin P, ((if k.val=0 then mol.tagMultipole (P-1) X (pos y) else 0) •
      A.termCoordinate i.val l X a X) * E.alignedTerm j J l₀ U y ⟨i,a,k⟩) +
      (∑ k : Fin P, (if k.val=0 then tagDifferential D P (A.termCoordinate i.val l X a) X else 0) *
        E.alignedTerm j J l₀ U y ⟨i,a,k⟩) =
      mol.tagOperator D P (pos y) (A.termCoordinate i.val l X a) X * (if P ≤ J then E.innerTerm ⟨i.val,a⟩ (J-P) l₀ y U else 0) := by rw [←Finset.sum_add_distrib]; simp_rw [←add_mul]; exact hsingle
  rw [add_assoc]
  exact congrArg₂ (·+·) hcross hfac

end PairConeInitial
end MolecularGround
