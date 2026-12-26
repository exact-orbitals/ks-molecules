module
public import MolecularGround.Analysis.PairStrictRecord
public import MolecularGround.Analysis.ConeIndexShift
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
open ExteriorWeight
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)} {A : PairConeInitial mol D L C}

/-- All rebased coefficients, with finitely many predecessors each. -/
abbrev FullIndex (A : PairConeInitial mol D L C) := Σ j : ℕ, Fin (A.F j).size

def fullLower (A : PairConeInitial mol D L C) (i : A.FullIndex) : Finset A.FullIndex :=
  (Finset.range i.1).sigma (fun j => Finset.univ)

@[simp] lemma mem_fullLower (A : PairConeInitial mol D L C) {i i' : A.FullIndex} :
    i'∈A.fullLower i ↔ i'.1 < i.1 := by
  simp [fullLower]

def EvaluationBasis.fullFactor (B : EvaluationBasis A) (i i' : A.FullIndex) (k : ℕ) :
    Config 1 → Config 1 → ℂ :=
  A.sourceDegree i.1 i'.1 (B.logarithm i.1 i.2) (B.direction i.1 i.2) i'.2 k

lemma EvaluationBasis.fullSource_eq (B : EvaluationBasis A) (hC : IsDirectionCone C)
    (hm : 1 ≤ m) (i : A.FullIndex) (y : Config 2) :
    B.coefficientSource i.1 i.2 y = ∑ i' ∈ A.fullLower i, ∑ k∈Finset.range (i.1-i'.1),
      B.fullFactor i i' k (pairDivision.leaving y) (pairDivision.staying y) *
        (A.F i'.1).space i'.2 y := by
  classical
  unfold coefficientSource fullLower
  rw [A.sourceAt_eq_sum_multipliers hC hm i.1 (B.logarithm _ _) (B.mem _ _),Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]; unfold fullFactor; simp only [Sigma.fst, Sigma.snd]; rw [A.sum_sourceDegree _ _ (Finset.mem_range.1 hj)]

/-- The countable system of all coefficients satisfies the hypotheses of the expansion on a cone.
Each finite part has its own positive weight for the electron that stays. -/
theorem EvaluationBasis.isConeSystem_full (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C) {d : ℝ} (hd : 0 < d)
    (hL : L+d^2/2 < 0) (hrate : ∀ j, ENNReal.ofReal d ≤ (W j).d) :
    IsConeSystem mol pairDivision d (L+1/2*d^2) ({0}ᶜ:Set (Config 1))
      (fun i : A.FullIndex => i.1) A.fullLower B.fullFactor
      (fun i => (A.F i.1).space i.2) := by
  refine ⟨by decide,by decide,hd,fun _ => by linarith,isDirectionCone_single,
    fun i i' hi' => A.mem_fullLower.1 hi',?_,?_,?_⟩
  · intro i i' hi' k hk
    exact A.sourceDegree_isFactor hC i.1 i'.1 (B.logarithm _ _) (B.mem _ _) i'.2 k
  · intro i
    obtain ⟨β,hβ,hW⟩ := B.exists_prefix_weights hC hm W hd hL i.1 (fun j _ => hrate j)
    have hsol := (hW i.1 le_rfl i.2).1
    rw [funext (B.fullSource_eq hC hm i)] at hsol
    convert hsol using 1 <;> ring
  · intro i
    obtain ⟨β,hβ,hW⟩ := B.exists_prefix_weights hC hm W hd hL i.1 (fun j _ => hrate j)
    have hw := (hW i.1 le_rfl i.2).2
    apply hasStayingWeight_of_joint hβ
    intro t ht
    by_cases ht0 : 0 ≤ t
    · exact hw t ht0 ht
    · exact memLp_jointWeight_mono (le_of_not_ge ht0) le_rfl (hw 0 le_rfl hd)

end PairConeInitial
end MolecularGround
