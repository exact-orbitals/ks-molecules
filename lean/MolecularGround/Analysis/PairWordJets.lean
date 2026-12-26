module
public import MolecularGround.Analysis.PairJetGrowth
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pairLogWord (K : ℕ) : List E → (E→PairLogPolynomial) → E→PairLogPolynomial
  | [],p => p
  | v::w,p => pairLogDirectional K v (pairLogWord K w p)

def scalarComplexWord : List E → (E→ℂ) → E→ℂ
  | [],f => f
  | v::w,f => fun x => fderiv ℝ (scalarComplexWord w f) x v

lemma pairLogWord_degree {U : Set E} (hU : IsOpen U) (K : ℕ) (w : List E)
    (p : E→PairLogPolynomial) (hp : ∀ x∈U,(p x).totalDegree≤K) :
    ∀ x∈U,(pairLogWord K w p x).totalDegree≤K := by
  induction w with
  | nil => exact hp
  | cons v w ih => exact fun x hx=>pairLogDirectional_degree hU K v _ ih hx

lemma pairLogWord_smooth {U : Set E} (hU : IsOpen U) (K : ℕ) (w : List E)
    (p : E→PairLogPolynomial) (hp : PairLogSmooth U p)
    (hk : ∀ x∈U,(p x).totalDegree≤K) : PairLogSmooth U (pairLogWord K w p) := by
  induction w with
  | nil => exact hp
  | cons v w ih => exact pairLogDirectional_smooth hU K v ih (pairLogWord_degree hU K w p hk)

lemma scalarComplexWord_smooth {U : Set E} (hU : IsOpen U) (w : List E)
    (f : E→ℂ) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (scalarComplexWord w f) U := by
  induction w with
  | nil=>exact hf
  | cons v w ih=>exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Every assignment of directions to the kernel and coefficient except
all directions to the coefficient. Multiplicities are retained. -/
def properWordSplits : List E → List (List E × List E)
  | [] => []
  | v::w => ([v],w) :: ((properWordSplits w).flatMap fun ab=>[(v::ab.1,ab.2),(ab.1,v::ab.2)])

lemma properWordSplits_right_shorter (w : List E) (ab : List E×List E)
    (hab : ab∈properWordSplits w) : ab.2.length < w.length := by
  induction w generalizing ab with
  | nil=>simp [properWordSplits] at hab
  | cons v w ih=>
    simp only [properWordSplits,List.mem_cons,List.mem_flatMap] at hab
    rcases hab with rfl | ⟨ab',h,h'⟩
    · simp
    · have hlt := ih ab' h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h'
      rcases h' with rfl | rfl <;> simp <;> omega

/-- Complexification commutes with each real directional word. -/
lemma scalarComplexWord_ofReal {U : Set E} (hU : IsOpen U) (w : List E)
    {f : E→ℝ} (hf : ∀ x∈U,AnalyticAt ℝ f x) :
    Set.EqOn (scalarComplexWord w (fun x=>(f x:ℂ)))
      (fun x=>(directionalWord w f x:ℂ)) U := by
  induction w with
  | nil=>intro x hx; rfl
  | cons v w ih=>
    intro x hx
    have h : scalarComplexWord w (fun x=>(f x:ℂ)) =ᶠ[𝓝 x]
        (fun x=>(directionalWord w f x:ℂ)) := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih hy
    simp only [scalarComplexWord,directionalWord,directionalDerivative,h.fderiv_eq]
    have hd := (analyticAt_directionalWord (hf x hx) w).differentiableAt
    have hcomp := ((Complex.ofRealCLM.hasFDerivAt).comp x hd.hasFDerivAt).fderiv
    change (fderiv ℝ (Complex.ofRealCLM ∘ directionalWord w f) x) v = _
    rw [hcomp]
    rfl

end MolecularGround

namespace MolecularGround
open MvPolynomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mixed kernel/coefficient terms produced by differentiated
transport, with multiplicity and ordered directional words. -/
def pairMixedTerm (K : ℕ) (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (ab : List E×List E) (n : ℕ) (x : E) : PairLogPolynomial :=
  ∑ k∈Finset.range (n-1), scalarComplexWord ab.1 (u (n-k-1)) x • pairLogWord K ab.2 (c k) x

def pairMixedSum (K : ℕ) (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (xs : List (List E×List E)) (n : ℕ) (x : E) : PairLogPolynomial :=
  (xs.map (fun ab=>pairMixedTerm K u c ab n x)).sum

lemma pairMixedTerm_smooth {U : Set E} (hU : IsOpen U) (K : ℕ)
    (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (hu : ∀ n,ContDiffOn ℝ ∞ (u n) U) (hc : ∀ n,PairLogSmooth U (c n))
    (hk : ∀ n x,x∈U → (c n x).totalDegree≤K) (ab : List E×List E) (n : ℕ) :
    PairLogSmooth U (pairMixedTerm K u c ab n) := by
  exact PairLogSmooth.sum _ _ fun k _=>
    (pairLogWord_smooth hU K ab.2 _ (hc k) (hk k)).smul (scalarComplexWord_smooth hU ab.1 _ (hu _))

lemma pairMixedTerm_degree {U : Set E} (hU : IsOpen U) (K : ℕ)
    (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (hk : ∀ n x,x∈U → (c n x).totalDegree≤K) (ab : List E×List E) (n : ℕ) :
    ∀ x∈U,(pairMixedTerm K u c ab n x).totalDegree≤K := by
  intro x hx
  exact totalDegree_finsetSum_le fun k _=>(totalDegree_smul_le _ _).trans
    (pairLogWord_degree hU K ab.2 _ (hk k) x hx)

lemma pairMixedTerm_directional {U : Set E} (hU : IsOpen U) (K : ℕ)
    (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (hu : ∀ n,ContDiffOn ℝ ∞ (u n) U) (hc : ∀ n,PairLogSmooth U (c n))
    (hk : ∀ n x,x∈U → (c n x).totalDegree≤K) (ab : List E×List E) (n : ℕ)
    (v : E) {x : E} (hx : x∈U) :
    pairLogDirectional K v (pairMixedTerm K u c ab n) x =
      pairMixedTerm K u c (v::ab.1,ab.2) n x+pairMixedTerm K u c (ab.1,v::ab.2) n x := by
  unfold pairMixedTerm
  rw [pairLogDirectional_sum hU K v _ _ (fun k _=>
    (pairLogWord_smooth hU K ab.2 _ (hc k) (hk k)).smul (scalarComplexWord_smooth hU ab.1 _ (hu _)))
    (fun k _ y hy=>(totalDegree_smul_le _ _).trans (pairLogWord_degree hU K ab.2 _ (hk k) y hy)) hx,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hkn
  rw [pairLogDirectional_smul hU K v (pairLogWord_smooth hU K ab.2 _ (hc k) (hk k))
    (scalarComplexWord_smooth hU ab.1 _ (hu _)) (pairLogWord_degree hU K ab.2 _ (hk k)) hx]
  simp only [pairLogWord,scalarComplexWord,add_comm]

lemma pairMixedSum_smooth {U : Set E} (hU : IsOpen U) (K : ℕ)
    (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (hu : ∀ n,ContDiffOn ℝ ∞ (u n) U) (hc : ∀ n,PairLogSmooth U (c n))
    (hk : ∀ n x,x∈U → (c n x).totalDegree≤K) (xs : List (List E×List E)) (n : ℕ) :
    PairLogSmooth U (pairMixedSum K u c xs n) := by
  induction xs with
  | nil=>exact PairLogSmooth.const 0
  | cons a xs ih=>exact (pairMixedTerm_smooth hU K u c hu hc hk a n).add ih

lemma pairMixedSum_degree {U : Set E} (hU : IsOpen U) (K : ℕ)
    (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (hk : ∀ n x,x∈U → (c n x).totalDegree≤K) (xs : List (List E×List E)) (n : ℕ) :
    ∀ x∈U,(pairMixedSum K u c xs n x).totalDegree≤K := by
  induction xs with
  | nil=>simp [pairMixedSum]
  | cons a xs ih=>
    intro x hx
    exact (totalDegree_add _ _).trans (max_le (pairMixedTerm_degree hU K u c hk a n x hx) (ih x hx))

lemma pairMixedSum_directional {U : Set E} (hU : IsOpen U) (K : ℕ)
    (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (hu : ∀ n,ContDiffOn ℝ ∞ (u n) U) (hc : ∀ n,PairLogSmooth U (c n))
    (hk : ∀ n x,x∈U → (c n x).totalDegree≤K) (xs : List (List E×List E)) (n : ℕ)
    (v : E) {x : E} (hx : x∈U) :
    pairLogDirectional K v (pairMixedSum K u c xs n) x =
      pairMixedSum K u c (xs.flatMap fun ab=>[(v::ab.1,ab.2),(ab.1,v::ab.2)]) n x := by
  induction xs with
  | nil=>simp [pairMixedSum,pairLogDirectional,pairLogDirectionalCoeff]
  | cons a xs ih=>
    change pairLogDirectional K v (fun y=>pairMixedTerm K u c a n y+pairMixedSum K u c xs n y) x = _
    rw [pairLogDirectional_add hU K v (pairMixedTerm_smooth hU K u c hu hc hk a n)
      (pairMixedSum_smooth hU K u c hu hc hk xs n) (pairMixedTerm_degree hU K u c hk a n)
      (pairMixedSum_degree hU K u c hk xs n) hx,pairMixedTerm_directional hU K u c hu hc hk a n v hx,ih]
    simp [pairMixedSum,add_assoc]

end MolecularGround
