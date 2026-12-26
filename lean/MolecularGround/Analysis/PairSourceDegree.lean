module
public import MolecularGround.Analysis.PairSourceMultipliers
public import MolecularGround.Analysis.SplitSourceFactors
public import MolecularGround.Analysis.PairEscapeWeights
open MeasureTheory Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- Decompose a fixed outer-tag multipole into the homogeneous polynomial of
the newly leaving electron and the remaining terms independent of that
electron. At degree zero both contributions belong to the same component. -/
def Molecule.pairMultipoleDegree (mol : Molecule) {m : ℕ} (h k : ℕ) (X : Config m)
    (A B : Config 1) : ℝ :=
  (if k=h then ∑ i : Fin m, multipole h (pos X i) (pos A 0) else 0) +
  (if k=0 then
    ∑ i : Fin m, (multipole h (pos X i) (pos B 0) -
      ∑ a, mol.charge a * multipole h (pos X i) (mol.position a)) +
    if h=0 then ∑ i : Fin m, ∑ j : Fin m, if i<j then 1/dist (pos X i) (pos X j) else 0 else 0
  else 0)

lemma Molecule.sum_pairMultipoleDegree (mol : Molecule) {m : ℕ} (h : ℕ)
    (X : Config m) (y : Config 2) :
    (∑ k∈Finset.range (h+1),
      mol.pairMultipoleDegree h k X (pairDivision.leaving y) (pairDivision.staying y)) =
      mol.tagMultipole h X (pos y) := by
  classical
  simp only [Molecule.pairMultipoleDegree,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_self,Nat.zero_lt_succ,
    if_true,Division.pos_leaving,Division.pos_staying,pairDivision_inl,pairDivision_inr]
  simp only [Molecule.tagMultipole,Fin.sum_univ_two, Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- The source multiplier from an evaluated coefficient, decomposed by
homogeneous degrees of the second tag. The derivative terms enter degree zero. -/
def sourceDegree (A : PairConeInitial mol D L C) (j i : ℕ) (l : ℝ)
    (X : Config m) (a : Fin (A.F i).size) (k : ℕ) (U V : Config 1) : ℂ :=
  (-(A.amplitude j l X)⁻¹) •
    (mol.pairMultipoleDegree (j-i-1) k X U V • A.termCoordinate i l X a X +
      if k=0 then tagDifferential D (j-i) (A.termCoordinate i l X a) X else 0)

lemma sum_sourceDegree (A : PairConeInitial mol D L C) (j i : ℕ) (hi : i<j)
    (l : ℝ) (X : Config m) (a : Fin (A.F i).size) (y : Config 2) :
    (∑ k∈Finset.range (j-i),
      A.sourceDegree j i l X a k (pairDivision.leaving y) (pairDivision.staying y)) =
      A.sourceMultiplier j i l X a y := by
  unfold sourceDegree sourceMultiplier
  rw [← Finset.smul_sum,Finset.sum_add_distrib,← Finset.sum_smul]
  have hr : j-i-1+1=j-i := by omega
  have hsum := mol.sum_pairMultipoleDegree (j-i-1) X y
  rw [hr] at hsum
  rw [hsum]
  simp [Finset.sum_ite_eq',Nat.not_le_of_lt hi]

end PairConeInitial
end MolecularGround
