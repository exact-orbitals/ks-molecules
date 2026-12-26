module
public import MolecularGround.Analysis.PairSecondExpansion
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j,LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The coefficient of t^n at fixed total order i in the double expansion.
The logarithms of the two radial lengths remain independent symbols. The
second expansion's order is r+i, because all orders below r vanish. -/
def SecondExpansion.doubleCoeff (E : SecondExpansion B W slow) (i n : ℕ)
    (l₀ l₁ : ℝ) (X : Config m) (U : Config 1) (y : Config 1) : ℂ :=
  ∑ a : Fin (A.F (slow.index+n)).size,
    (A.F (slow.index+n)).factor l₁ X a *
      (E.F ⟨slow.index+n,a⟩ (slow.index+i)).value l₀ U y

/-- At a selected outer evaluation, delta coordinates isolate the
corresponding second-expansion coefficient exactly. -/
lemma SecondExpansion.doubleCoeff_at_selected (E : SecondExpansion B W slow)
    (i n : ℕ) (a : Fin (A.F (slow.index+n)).size) (l₀ : ℝ) (U y : Config 1) :
    E.doubleCoeff i n l₀ (B.logarithm _ a) (B.direction _ a) U y =
      (E.F ⟨slow.index+n,a⟩ (slow.index+i)).value l₀ U y := by
  classical
  simp only [doubleCoeff,B.delta,Pi.single_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The leading double coefficient is not zero for some evaluation, since the evaluations are linearly
independent coordinates. -/
lemma SecondExpansion.doubleCoeff_nonzero (E : SecondExpansion B W slow) :
    ∃ l₁ X U, X∈C ∧ U∈({0}ᶜ : Set (Config 1)) ∧
      ¬ E.doubleCoeff 0 0 0 l₁ X U =ᵐ[volume] 0 := by
  obtain ⟨⟨j,a⟩,hj,U,hU,hne⟩ := E.nonzero
  change j=slow.index at hj
  subst j
  let a' : Fin (A.F (slow.index+0)).size := by simpa using a
  refine ⟨B.logarithm _ a',B.direction _ a',U,B.mem _ a',hU,?_⟩
  have he : E.doubleCoeff 0 0 0 (B.logarithm _ a') (B.direction _ a') U =
      (E.F ⟨slow.index,a⟩ slow.index).value 0 U := by
    funext y
    simpa [a'] using E.doubleCoeff_at_selected 0 0 a' 0 U y
  rw [he]
  exact hne

/-- All coefficients of the double series are zero at the origin, as finite linear combinations of
such functions. -/
lemma SecondExpansion.doubleCoeff_vanishes (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l₁ : ℝ) (X : Config m) (U : Config 1) :
    VanishesWhen 0 0 (E.doubleCoeff i n l₀ l₁ X U) := by
  classical
  have hm (a : Fin (A.F (slow.index+n)).size) :
      MemLp ((E.F ⟨slow.index+n,a⟩ (slow.index+i)).value l₀ U) 2 volume := by
    obtain ⟨w,hw,hW⟩ := (E.regular ⟨slow.index+n,a⟩ (slow.index+i)).isWeightedH2
    obtain ⟨_,g,l,h2,_⟩ := (hW l₀ U).1
    exact h2.hasH1Gradient.memLp
  have hz (a : Fin (A.F (slow.index+n)).size) :
      VanishesWhen 0 0 ((E.F ⟨slow.index+n,a⟩ (slow.index+i)).value l₀ U) := by
    let F := E.F ⟨slow.index+n,a⟩ (slow.index+i)
    obtain ⟨w,hw,hW⟩ := (E.regular ⟨slow.index+n,a⟩ (slow.index+i)).weight
    rw [funext (F.value_eq l₀ U)]
    refine value_vanishes_sum Finset.univ _ 0 ?_ ?_
    · intro k hk
      exact (E.zero _ _ k).const_mul _
    · intro k hk
      obtain ⟨_,g,l,h2,_⟩ := hW k
      exact h2.hasH1Gradient.memLp.const_mul _
  exact value_vanishes_sum Finset.univ _ 0 (fun a _=>(hz a).const_mul _) (fun a _=>(hm a).const_mul _)

end PairConeInitial
end MolecularGround
