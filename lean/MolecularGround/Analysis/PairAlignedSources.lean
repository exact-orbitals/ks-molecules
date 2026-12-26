module
public import MolecularGround.Analysis.PairAlignedRelation
open MeasureTheory Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Raw second coefficient, before shifting the first nonzero index. -/
def SecondExpansion.innerTerm (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ) (y : Config 1) : Config 1 → ℂ :=
  seriesTerm (tagExponent mol 1 slow.rate) ((i.1:ℤ)-(s:ℤ))
    (fun l U=>(E.F i s).value l U y) l₀

def SecondExpansion.alignedTerm (E : SecondExpansion B W slow)
    (j J : ℕ) (l₀ : ℝ) (U y : Config 1) (i : A.RelationIndex j) : ℂ :=
  if j ≤ i.1.val+J+i.2.2.val then
    E.innerTerm ⟨i.1.val,i.2.1⟩ (i.1.val+J+i.2.2.val-j) l₀ y U else 0

/-- Aligned second-order source with the original, arbitrary outer evaluation. -/
def SecondExpansion.alignedSource (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
  ∑ i : A.RelationIndex j,
    A.sourceDegree j i.1 l X i.2.1 i.2.2 U y * E.alignedTerm j J l₀ U y i

/-- The exact reconstructed source relation in the second expansion, after
aligning all powers. It directly substitutes the physical outer derivative
expression into the summed inner coefficient equations. -/
theorem SecondExpansion.alignedSource_eq (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1, E.alignedSource j J l l₀ X U y =
      ∑ a : Fin (A.F j).size, (A.F j).factor l X a *
        E.alignedSource j J (B.logarithm j a) l₀ (B.direction j a) U y := by
  classical
  filter_upwards [B.aligned_relation hC hm W E j l hX j J l₀ hU] with y hy
  have hzero : (∑ i : A.RelationIndex j,
      B.relationFactor j l X i U y * E.alignedTerm j J l₀ U y i)=0 := by
    convert hy using 1
    apply Finset.sum_congr rfl
    intro i hi
    unfold alignedTerm innerTerm
    split_ifs <;> simp
  unfold EvaluationBasis.relationFactor at hzero
  simp_rw [sub_mul,Finset.sum_mul] at hzero
  rw [Finset.sum_sub_distrib,Finset.sum_comm] at hzero
  have he := sub_eq_zero.1 hzero
  unfold alignedSource
  simp_rw [Finset.mul_sum]
  convert he using 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- For a selected basis member, the explicit finite relation index recovers
the source occurring in the true forced-system equation. -/
theorem SecondExpansion.alignedSource_basis_eq (E : SecondExpansion B W slow)
    (j J : ℕ) (a : Fin (A.F j).size) (l₀ : ℝ) (U y : Config 1) :
    E.alignedSource j J (B.logarithm j a) l₀ (B.direction j a) U y =
      ∑ i'∈A.fullLower (⟨j,a⟩:A.FullIndex), ∑ k∈Finset.range (j-i'.1),
        if j ≤ i'.1+J+k then B.fullFactor ⟨j,a⟩ i' k U y *
          E.innerTerm i' (i'.1+J+k-j) l₀ y U else 0 := by
  classical
  unfold alignedSource
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  unfold fullLower
  rw [Finset.sum_sigma]
  let g := fun i : ℕ=>∑ a' : Fin (A.F i).size, ∑ k∈Finset.range (j-i),
        if j ≤ i+J+k then B.fullFactor ⟨j,a⟩ ⟨i,a'⟩ k U y *
          E.innerTerm ⟨i,a'⟩ (i+J+k-j) l₀ y U else 0
  change _ = ∑ i∈Finset.range j, g i
  rw [←Fin.sum_univ_eq_sum_range g]
  apply Finset.sum_congr rfl
  intro i hi
  unfold g
  apply Finset.sum_congr rfl
  intro a' ha'
  rw [←Fin.sum_univ_eq_sum_range (fun k=>if j ≤ i.val+J+k then B.fullFactor ⟨j,a⟩ ⟨i.val,a'⟩ k U y *
          E.innerTerm ⟨i.val,a'⟩ (i.val+J+k-j) l₀ y U else 0)]
  apply Finset.sum_congr rfl
  intro k hk
  unfold alignedTerm EvaluationBasis.fullFactor
  split_ifs <;> simp

end PairConeInitial
end MolecularGround
