module
public import MolecularGround.Analysis.PairFamilyAlgebra
public import MolecularGround.Analysis.PairCoordinateSmooth
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma PairFamilyGrowth.constPoly {U : Set E} (hU : IsOpen U)
    (p : PairLogPolynomial) : PairFamilyGrowth U (fun _ _=>p) :=
  PairFamilyGrowth.fixed hU _ p.totalDegree (PairLogSmooth.const p) (fun _ _=>le_rfl)

lemma PairFamilyGrowth.C {U : Set E} (hU : IsOpen U) {f : ℕ→E→ℂ}
    (hf : ScalarFamilyGrowth U f) : PairFamilyGrowth U (fun n x=>MvPolynomial.C (f n x)) := by
  have h := PairFamilyGrowth.monomial hU 0 hf
  simpa only [monomial_zero'] using h

lemma PairFamilyGrowth.pow {U : Set E} (hU : IsOpen U) {f : ℕ→E→PairLogPolynomial}
    (hf : PairFamilyGrowth U f) (k : ℕ) :
    PairFamilyGrowth U (fun n x=>f n x^k) := by
  induction k with
  | zero=>simpa only [pow_zero] using PairFamilyGrowth.constPoly hU 1
  | succ k ih=>simpa only [pow_succ] using ih.mul hU hf

lemma PairFamilyGrowth.finset_sum {U : Set E} (hU : IsOpen U)
    {ι : Type*} (s : Finset ι) (f : ι→ℕ→E→PairLogPolynomial)
    (hf : ∀ a∈s,PairFamilyGrowth U (f a)) :
    PairFamilyGrowth U (fun n x=>∑ a∈s,f a n x) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using PairFamilyGrowth.constPoly hU 0
  | insert a s ha ih=>
    simpa only [Finset.sum_insert ha] using (hf a (by simp)).add hU
      (ih (fun b hb=>hf b (by simp [hb])))

lemma PairFamilyGrowth.congr {U : Set E} (hU : IsOpen U) {c g : ℕ→E→PairLogPolynomial}
    (hc : PairFamilyGrowth U c) (he : ∀ n,Set.EqOn (g n) (c n) U) :
    PairFamilyGrowth U g := by
  have hc' := hc
  obtain ⟨K,_,hK,_⟩ := hc'
  apply PairFamilyGrowth.of_scalar hU _ K
  · intro n x hx
    rw [he n hx]
    exact hK n x hx
  · intro a
    exact ScalarFamilyGrowth.congr hU (hc.coeff hU a) (fun n x hx=>congrArg (fun p=>p.coeff a) (he n hx))

/-- Translate one of the two independent logarithms by a smooth angular
scalar. This stays in a uniformly bounded degree polynomial family and
preserves all fixed angular-word geometric estimates. -/
def pairFamilyTranslate (K : ℕ) (c : ℕ→E→PairLogPolynomial) (q : Fin 2) (z : E→ℝ)
    (n : ℕ) (x : E) : PairLogPolynomial :=
  ∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),
    MvPolynomial.C ((c n x).coeff (pairLogMonomial a b)) *
      (MvPolynomial.X 0+if q=0 then MvPolynomial.C (z x:ℂ) else 0)^a *
      (MvPolynomial.X 1+if q=1 then MvPolynomial.C (z x:ℂ) else 0)^b

lemma pairFamilyTranslate_growth {U : Set E} (hU : IsOpen U) (K : ℕ)
    {c : ℕ→E→PairLogPolynomial} (hc : PairFamilyGrowth U c)
    (q : Fin 2) {z : E→ℝ} (hz : ContDiffOn ℝ ∞ z U) :
    PairFamilyGrowth U (pairFamilyTranslate K c q z) := by
  classical
  have hz' : ContDiffOn ℝ ∞ (fun x=>(z x:ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hz
  have hshift (a : Fin 2) : PairFamilyGrowth U
      (fun _ x=>MvPolynomial.X a+if q=a then MvPolynomial.C (z x:ℂ) else 0) := by
    apply PairFamilyGrowth.add hU (PairFamilyGrowth.constPoly hU _)
    by_cases hq : q=a
    · simpa only [ite_eq_left hq] using PairFamilyGrowth.C hU (ScalarFamilyGrowth.fixed hU hz')
    · simpa only [ite_eq_right hq] using PairFamilyGrowth.constPoly hU 0
  apply PairFamilyGrowth.finset_sum hU
  intro a ha
  apply PairFamilyGrowth.finset_sum hU
  intro b hb
  exact ((PairFamilyGrowth.C hU (hc.coeff hU (pairLogMonomial a b))).mul hU ((hshift 0).pow hU a)).mul hU
    ((hshift 1).pow hU b)

lemma pairFamilyTranslate_degree (K : ℕ) (c : ℕ→E→PairLogPolynomial) (q : Fin 2)
    (z : E→ℝ) (n : ℕ) (x : E) :
    (pairFamilyTranslate K c q z n x).totalDegree ≤ 2*K := by
  unfold pairFamilyTranslate
  apply totalDegree_finsetSum_le
  intro a ha
  apply totalDegree_finsetSum_le
  intro b hb
  have h₀ : (MvPolynomial.X (0:Fin 2)+if q=0 then MvPolynomial.C (z x:ℂ) else 0).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    split_ifs <;> simp
  have h₁ : (MvPolynomial.X (1:Fin 2)+if q=1 then MvPolynomial.C (z x:ℂ) else 0).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    split_ifs <;> simp
  have hC : (MvPolynomial.C ((c n x).coeff (pairLogMonomial a b)):PairLogPolynomial).totalDegree ≤ 0 := by simp
  refine (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add hC
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h₀))))
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h₁))) |>.trans ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  simp
  omega

lemma pairFamilyTranslate_eval (K : ℕ) (c : ℕ→E→PairLogPolynomial) (q : Fin 2)
    (z : E→ℝ) (n : ℕ) (x : E) (hc : (c n x).totalDegree≤K) (l₀ l : ℝ) :
    pairLogEval l₀ l (pairFamilyTranslate K c q z n x)=
      pairLogEval (l₀+if q=0 then z x else 0) (l+if q=1 then z x else 0) (c n x) := by
  rw [pairLogEval_grid _ hc]
  fin_cases q <;>
    simp [pairFamilyTranslate,pairLogEval,map_sum,map_mul,map_pow,Complex.ofReal_add]

end MolecularGround
