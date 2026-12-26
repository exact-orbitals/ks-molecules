module
public import MolecularGround.Analysis.PairSourceRelation
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C}

abbrev RelationIndex (A : PairConeInitial mol D L C) (j : ℕ) :=
  Σ i : Fin j, Fin (A.F i).size × Fin (j-i.val)

/-- At a given outer evaluation, take the exact difference between every
degree-resolved source and the basis-source combination. -/
def EvaluationBasis.relationFactor (B : EvaluationBasis A) (j : ℕ) (l : ℝ)
    (X : Config m) (i : A.RelationIndex j) (U V : Config 1) : ℂ :=
  A.sourceDegree j i.1 l X i.2.1 i.2.2 U V -
    ∑ a : Fin (A.F j).size, (A.F j).factor l X a *
      A.sourceDegree j i.1 (B.logarithm j a) (B.direction j a) i.2.1 i.2.2 U V

lemma EvaluationBasis.relationFactor_isSourceFactor (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (j : ℕ) (l : ℝ) {X : Config m} (hX : X∈C)
    (i : A.RelationIndex j) :
    IsSourceFactor ({0}ᶜ:Set (Config 1)) i.2.2.val (B.relationFactor j l X i) := by
  have h1 := IsSplit.of_isSourceFactor (A.sourceDegree_isFactor hC j i.1 l hX i.2.1 i.2.2)
  have h2 := IsSplit.sum (fun a : Fin (A.F j).size =>
    (IsSplit.of_isSourceFactor (A.sourceDegree_isFactor hC j i.1 (B.logarithm j a)
      (B.mem j a) i.2.1 i.2.2)).const_mul ((A.F j).factor l X a))
  convert (h1.add (h2.const_mul (-1:ℂ))).to_isSourceFactor using 1
  funext U V
  simp [relationFactor,sub_eq_add_neg]

/-- Explicit finite-sum degree decomposition of the physical source. -/
lemma sourceAt_eq_relationIndex_sum (A : PairConeInitial mol D L C)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (j : ℕ) (l : ℝ) {X : Config m} (hX : X∈C)
    (y : Config 2) :
    A.sourceAt j l X y = ∑ i : A.RelationIndex j,
      A.sourceDegree j i.1 l X i.2.1 i.2.2 (pairDivision.leaving y) (pairDivision.staying y) *
        (A.F i.1).space i.2.1 y := by
  classical
  rw [A.sourceAt_eq_sum_multipliers hC hm j l hX]
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ=>∑ a, A.sourceMultiplier j i l X a y * (A.F i).space a y)]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  rw [←Finset.sum_mul,←A.sum_sourceDegree j i i.isLt l X a y]
  rw [Fin.sum_univ_eq_sum_range (fun k=>A.sourceDegree j i l X a k (pairDivision.leaving y) (pairDivision.staying y))]

lemma EvaluationBasis.relationFactor_zero (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C) {d : ℝ} (hd : 0 < d)
    (hL : L+d^2/2 < 0) (hrate : ∀ j, ENNReal.ofReal d ≤ (W j).d)
    (j : ℕ) (l : ℝ) {X : Config m} (hX : X∈C) :
    ∀ᵐ y : Config 2,
      ∑ i : A.RelationIndex j, B.relationFactor j l X i
        (pairDivision.leaving y) (pairDivision.staying y) * (A.F i.1).space i.2.1 y = 0 := by
  classical
  filter_upwards [B.sourceAt_eq_basisSource hC hm W hd hL hrate j l hX] with y hy
  change _ = _ at hy
  rw [A.sourceAt_eq_relationIndex_sum hC hm j l hX] at hy
  have he (a : Fin (A.F j).size) :
      B.coefficientSource j a y = ∑ i : A.RelationIndex j,
        A.sourceDegree j i.1 (B.logarithm j a) (B.direction j a) i.2.1 i.2.2
          (pairDivision.leaving y) (pairDivision.staying y) * (A.F i.1).space i.2.1 y :=
    A.sourceAt_eq_relationIndex_sum hC hm j (B.logarithm j a) (B.mem j a) y
  simp_rw [he,Finset.mul_sum] at hy
  unfold relationFactor
  simp_rw [sub_mul,Finset.sum_mul]
  rw [Finset.sum_sub_distrib,Finset.sum_comm] 
  apply sub_eq_zero.2
  convert hy using 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The compatibility of the aligned sources gives the identity of the coefficients for the
difference of the outer sources. -/
theorem EvaluationBasis.aligned_relation (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C) {slow : Slowest A W}
    (E : SecondExpansion B W slow)
    (j : ℕ) (l : ℝ) {X : Config m} (hX : X∈C) (g J : ℕ) (l₀ : ℝ)
    {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1,
      (∑ i : A.RelationIndex j, if g ≤ i.1.val+J+i.2.2.val then
        B.relationFactor j l X i U y *
          seriesTerm (tagExponent mol 1 slow.rate) ((i.1.val:ℤ)-(i.1.val+J+i.2.2.val-g:ℕ))
            (fun l U=>(E.F ⟨i.1.val,i.2.1⟩ (i.1.val+J+i.2.2.val-g)).value l U y) l₀ U
      else 0) = 0 := by
  classical
  let e := Fintype.equivFin (A.RelationIndex j)
  let idx (i : A.RelationIndex j) : A.FullIndex := ⟨i.1,i.2.1⟩
  have hfac (i : Fin (Fintype.card (A.RelationIndex j))) :=
    B.relationFactor_isSourceFactor hC j l hX (e.symm i)
  have hrates : ∀ j, ENNReal.ofReal slow.rate≤(W j).d := by
    intro j; rw [←slow.rate_eq]; exact slow.all_rates j
  have hz := B.relationFactor_zero hC hm W slow.rate_pos (by linarith [slow.level_neg]) hrates j l hX
  have hzero : ∀ᵐ x : Config 2, pairDivision.leaving x∈({0}ᶜ:Set (Config 1)) →
      ∑ i : Fin (Fintype.card (A.RelationIndex j)),
        B.relationFactor j l X (e.symm i) (pairDivision.leaving x) (pairDivision.staying x) *
          (A.F (idx (e.symm i)).1).space (idx (e.symm i)).2 x=0 := by
    filter_upwards [hz] with y hy _
    exact (Equiv.sum_comp e.symm (fun i : A.RelationIndex j=>B.relationFactor j l X i (pairDivision.leaving y) (pairDivision.staying y) * (A.F i.1).space i.2.1 y)).trans hy
  have h := E.relations _ (idx ∘ e.symm) (fun i=>(e.symm i).2.2.val)
    (fun i=>B.relationFactor j l X (e.symm i)) hfac hzero g J l₀ U hU
  filter_upwards [h] with y hy
  simp only [Function.comp_apply] at hy
  rw [←Equiv.sum_comp e.symm (fun i : A.RelationIndex j=>if g ≤ i.1.val+J+i.2.2.val then
        B.relationFactor j l X i U y *
          seriesTerm (tagExponent mol 1 slow.rate) ((i.1.val:ℤ)-(i.1.val+J+i.2.2.val-g:ℕ))
            (fun l U=>(E.F ⟨i.1.val,i.2.1⟩ (i.1.val+J+i.2.2.val-g)).value l U y) l₀ U
      else 0)]
  exact hy

end PairConeInitial
end MolecularGround
