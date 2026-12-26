module
public import MolecularGround.Analysis.PairSourceDegree
open MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- An index in the truncation of the first-expansion basis through grade R.
Strict-record arguments only need this finite truncation. -/
abbrev TruncatedIndex (A : PairConeInitial mol D L C) (R : ℕ) :=
  Σ j : Fin (R+1), Fin (A.F j).size

def lowerIndices (A : PairConeInitial mol D L C) {R : ℕ}
    (i : A.TruncatedIndex R) : Finset (A.TruncatedIndex R) :=
  Finset.univ.filter (fun j => j.1.val < i.1.val)

@[simp] lemma mem_lowerIndices (A : PairConeInitial mol D L C) {R : ℕ}
    (i j : A.TruncatedIndex R) :
    j∈A.lowerIndices i ↔ j.1.val < i.1.val := by
  simp [lowerIndices]

/-- Once the coordinates have been rebased to evaluations, choose
a corresponding evaluation point for each coefficient. -/
structure EvaluationBasis (A : PairConeInitial mol D L C) where
  logarithm : ∀ j, Fin (A.F j).size → ℝ
  direction : ∀ j, Fin (A.F j).size → Config m
  mem : ∀ j a, direction j a∈C
  value : ∀ j a, (A.F j).space a = (A.F j).value (logarithm j a) (direction j a)
  delta : ∀ j a, (A.F j).factor (logarithm j a) (direction j a)=Pi.single a 1

namespace EvaluationBasis
variable {A : PairConeInitial mol D L C}

theorem exists_of_evaluations (h : ∀ j a, ∃ l X, X∈C ∧
    (A.F j).space a=(A.F j).value l X ∧ (A.F j).factor l X=Pi.single a 1) : Nonempty (EvaluationBasis A) := by
  choose l X hX hEq hdelta using h
  exact ⟨⟨l,X,hX,hEq,hdelta⟩⟩

/-- Exact lower coefficient factor, in the forced second-removal system. -/
def factor (B : EvaluationBasis A) {R : ℕ} (i i' : A.TruncatedIndex R)
    (k : ℕ) : Config 1 → Config 1 → ℂ :=
  A.sourceDegree i.1.val i'.1.val (B.logarithm i.1 i.2) (B.direction i.1 i.2) i'.2 k

/-- Source associated to a truncated coefficient. -/
def source (B : EvaluationBasis A) {R : ℕ} (i : A.TruncatedIndex R) : Config 2 → ℂ :=
  A.sourceAt i.1.val (B.logarithm i.1 i.2) (B.direction i.1 i.2)

theorem source_component_eq (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) {R : ℕ} (i : A.TruncatedIndex R) (y : Config 2) :
    B.source i y = ∑ i'∈A.lowerIndices i, ∑ k∈Finset.range (i.1.val-i'.1.val),
      B.factor i i' k (pairDivision.leaving y) (pairDivision.staying y) *
        (A.F i'.1).space i'.2 y := by
  classical
  unfold source
  rw [A.sourceAt_eq_sum_multipliers hC hm i.1.val (B.logarithm _ _) (B.mem _ _)]
  -- The finite dependent sum is exactly the range of grades below i.
  have hs : (A.lowerIndices i) =
      ((Finset.univ.filter (fun j : Fin (R+1) => j.val < i.1.val)).sigma
        (fun j => (Finset.univ : Finset (Fin (A.F j).size)))) := by
    ext j
    simp [lowerIndices]
  rw [hs,Finset.sum_sigma]
  have he (j : Fin (R+1)) (hj : j∈Finset.univ.filter (fun k : Fin (R+1) => k.val < i.1.val)) :
      (∑ a : Fin (A.F j).size, ∑ k∈Finset.range (i.1.val-j.val),
        B.factor i ⟨j,a⟩ k (pairDivision.leaving y) (pairDivision.staying y) *
          (A.F j).space a y) =
        ∑ a : Fin (A.F j).size,
          A.sourceMultiplier i.1.val j.val (B.logarithm i.1 i.2) (B.direction i.1 i.2) a y *
            (A.F j).space a y := by
    have hj' : j.val < i.1.val := by simpa using hj
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul]
    unfold factor
    rw [A.sum_sourceDegree _ _ hj']
  rw [Finset.sum_congr rfl he,Finset.sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < i.1.val then
    ∑ a : Fin (A.F j).size, A.sourceMultiplier i.1.val j (B.logarithm i.1 i.2)
      (B.direction i.1 i.2) a y * (A.F j).space a y else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp
  omega

end EvaluationBasis
end PairConeInitial
end MolecularGround
