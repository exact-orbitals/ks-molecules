module
public import MolecularGround.Analysis.PairScalarJetAlgebra
public import MolecularGround.Analysis.PairJetGrowth
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ScalarFamilyGrowth.add {U : Set E} (hU : IsOpen U) {f g : ℕ→E→ℂ}
    (hf : ScalarFamilyGrowth U f) (hg : ScalarFamilyGrowth U g) :
    ScalarFamilyGrowth U (fun n x=>f n x+g n x) := by
  let s : Fin 2→ℕ→E→ℂ := fun a n=>![f n,g n] a
  have hs (a : Fin 2) : ScalarFamilyGrowth U (s a) := by
    fin_cases a <;> simpa [s] using ‹ScalarFamilyGrowth U _›
  have hh := ScalarFamilyGrowth.finset_sum hU Finset.univ s (fun a _=>hs a)
  convert hh using 1
  funext n x
  simp [s,Fin.sum_univ_two]

lemma ScalarFamilyGrowth.index_const {U : Set E} (hU : IsOpen U) {a : ℕ→ℂ}
    (ha : ScalarGeometric a) : ScalarFamilyGrowth U (fun n _=>a n) := by
  refine ⟨fun _=>contDiffOn_const,fun x hx w=>?_⟩
  cases w with
  | nil=>exact ha
  | cons v w=>
    have he (n : ℕ) : scalarComplexWord (v::w) (fun _ : E=>a n)=fun _=>0 := by
      induction w generalizing v with
      | nil=>funext y; simp [scalarComplexWord,fderiv_const]
      | cons u us ih=>
        change (fun x=>fderiv ℝ (scalarComplexWord (u::us) (fun _ : E=>a n)) x v)=_
        rw [ih u]
        funext y
        simp
    simp_rw [he]
    exact ScalarGeometric.const 0

lemma ScalarGeometric.natCast : ScalarGeometric (fun n=>(n:ℂ)) := by
  refine ⟨1,by norm_num,2,by norm_num,fun n=>?_⟩
  simp only [Complex.norm_natCast,one_mul]
  have h : ∀ k : ℕ,k≤2^k := by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [pow_succ]
      have hp : 0< (2:ℕ)^k := by positivity
      omega
  exact_mod_cast h n

lemma ScalarFamilyGrowth.shiftGuard {U : Set E} (hU : IsOpen U)
    {f : ℕ→E→ℂ} (hf : ScalarFamilyGrowth U f) (s : ℕ) :
    ScalarFamilyGrowth U (fun n x=>if s≤n then f (n-s) x else 0) := by
  refine ⟨fun n=>?_,fun x hx w=>?_⟩
  · by_cases h : s≤n
    · simpa only [if_pos h] using hf.1 (n-s)
    · simpa only [if_neg h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E=>(0:ℂ)) U)
  · obtain ⟨A,hA,B,hB,h⟩ := hf.2 x hx w
    refine ⟨A,hA,max 1 B,by positivity,fun n=>?_⟩
    by_cases hn : s≤n
    · simp only [if_pos hn]
      exact (h (n-s)).trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hB.le (le_max_right 1 B) _).trans
          (pow_le_pow_right₀ (le_max_left 1 B) (Nat.sub_le _ _))) hA.le)
    · simp only [if_neg hn]
      have he (u : List E) : scalarComplexWord u (fun _ : E=>(0:ℂ))=fun _=>0 := by
        induction u with
        | nil=>rfl
        | cons v u ih=>
          change (fun x=>fderiv ℝ (scalarComplexWord u (fun _ : E=>(0:ℂ))) x v)=_
          rw [ih]
          funext y
          simp
      rw [he w,norm_zero]
      positivity

lemma PairFamilyGrowth.coeff {U : Set E} (hU : IsOpen U)
    {c : ℕ→E→PairLogPolynomial} (hc : PairFamilyGrowth U c) (m : Fin 2→₀ℕ) :
    ScalarFamilyGrowth U (fun n x=>(c n x).coeff m) := by
  obtain ⟨K,hs,hK,hg⟩ := (pairFamilyGrowth_iff_coefficients hU c).1 hc
  exact ⟨fun n=>hs n m,fun x hx w=>hg x hx w m⟩

lemma PairFamilyGrowth.of_scalar {U : Set E} (hU : IsOpen U)
    (c : ℕ→E→PairLogPolynomial) (K : ℕ)
    (hK : ∀ n x,x∈U → (c n x).totalDegree≤K)
    (hc : ∀ m,ScalarFamilyGrowth U (fun n x=>(c n x).coeff m)) :
    PairFamilyGrowth U c :=
  (pairFamilyGrowth_iff_coefficients hU c).2
    ⟨K,fun n m=>(hc m).1 n,hK,fun x hx w m=>(hc m).2 x hx w⟩

lemma PairFamilyGrowth.fixed {U : Set E} (hU : IsOpen U)
    (f : E→PairLogPolynomial) (K : ℕ)
    (hf : PairLogSmooth U f) (hK : ∀ x∈U,(f x).totalDegree≤K) :
    PairFamilyGrowth U (fun _=>f) :=
  PairFamilyGrowth.of_scalar hU _ K (fun _=>hK)
    (fun m=>ScalarFamilyGrowth.fixed hU (hf m))

lemma PairFamilyGrowth.monomial {U : Set E} (hU : IsOpen U)
    (m : Fin 2→₀ℕ) {f : ℕ→E→ℂ} (hf : ScalarFamilyGrowth U f) :
    PairFamilyGrowth U (fun n x=>monomial m (f n x)) := by
  classical
  apply PairFamilyGrowth.of_scalar hU _ (m.sum fun _ n=>n)
  · intro n x hx
    exact totalDegree_monomial_le _ _
  · intro a
    by_cases h : m=a
    · simpa only [coeff_monomial,if_pos h] using hf
    · simpa only [coeff_monomial,if_neg h] using
        ScalarFamilyGrowth.fixed hU (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E=>(0:ℂ)) U)

lemma PairFamilyGrowth.add {U : Set E} (hU : IsOpen U) {c g : ℕ→E→PairLogPolynomial}
    (hc : PairFamilyGrowth U c) (hg : PairFamilyGrowth U g) :
    PairFamilyGrowth U (fun n x=>c n x+g n x) := by
  have hc' := hc
  obtain ⟨K,_,hK,_⟩ := hc'
  have hg' := hg
  obtain ⟨J,_,hJ,_⟩ := hg'
  apply PairFamilyGrowth.of_scalar hU _ (max K J)
  · intro n x hx
    exact (totalDegree_add _ _).trans (max_le_max (hK n x hx) (hJ n x hx))
  · intro m
    simpa only [MvPolynomial.coeff_add] using (hc.coeff hU m).add hU (hg.coeff hU m)

lemma PairFamilyGrowth.mul {U : Set E} (hU : IsOpen U) {c g : ℕ→E→PairLogPolynomial}
    (hc : PairFamilyGrowth U c) (hg : PairFamilyGrowth U g) :
    PairFamilyGrowth U (fun n x=>c n x*g n x) := by
  have hc' := hc
  obtain ⟨K,_,hK,_⟩ := hc'
  have hg' := hg
  obtain ⟨J,_,hJ,_⟩ := hg'
  apply PairFamilyGrowth.of_scalar hU _ (K+J)
  · intro n x hx
    exact (totalDegree_mul _ _).trans (add_le_add (hK n x hx) (hJ n x hx))
  · intro m
    simp only [coeff_mul]
    exact ScalarFamilyGrowth.finset_sum hU _ _ (fun ab _=>(hc.coeff hU ab.1).mul hU (hg.coeff hU ab.2))

lemma PairFamilyGrowth.directional {U : Set E} (hU : IsOpen U)
    {c : ℕ→E→PairLogPolynomial} (K : ℕ) (hc : PairFamilyGrowth U c)
    (hK : ∀ n x,x∈U → (c n x).totalDegree≤K) (v : E) :
    PairFamilyGrowth U (fun n=>pairLogDirectional K v (c n)) := by
  apply PairFamilyGrowth.of_scalar hU _ K
  · exact fun n x hx=>pairLogDirectional_degree hU K v _ (hK n) hx
  · intro m
    apply ScalarFamilyGrowth.congr hU ((hc.coeff hU m).directional hU v)
    intro n x hx
    exact pairLogDirectional_coeff hU K v _ (hK n) hx m

lemma PairFamilyGrowth.pderiv {U : Set E} (hU : IsOpen U)
    {c : ℕ→E→PairLogPolynomial} (hc : PairFamilyGrowth U c) (k : Fin 2) :
    PairFamilyGrowth U (fun n x=>pderiv k (c n x)) := by
  have hc' := hc
  obtain ⟨K,_,hK,_⟩ := hc'
  apply PairFamilyGrowth.of_scalar hU _ K
  · intro n x hx
    exact (pairPDeriv_degree_le _ _).trans (hK n x hx)
  · intro m
    simp only [coeff_pderiv]
    exact (hc.coeff hU _).mul hU (ScalarFamilyGrowth.fixed hU contDiffOn_const)

lemma PairFamilyGrowth.shiftGuard {U : Set E} (hU : IsOpen U)
    {c : ℕ→E→PairLogPolynomial} (hc : PairFamilyGrowth U c) (s : ℕ) :
    PairFamilyGrowth U (fun n x=>if s≤n then c (n-s) x else 0) := by
  have hc' := hc
  obtain ⟨K,_,hK,_⟩ := hc'
  apply PairFamilyGrowth.of_scalar hU _ K
  · intro n x hx
    split_ifs
    · exact hK _ _ hx
    · simp
  · intro m
    apply ScalarFamilyGrowth.congr hU ((hc.coeff hU m).shiftGuard hU s)
    intro n x hx
    split_ifs <;> simp

end MolecularGround
