module
public import MolecularGround.Analysis.PairFamilyLogTranslate
public import MolecularGround.Analysis.PairCoordinateLower
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact angular log-amplitude, with the log kept as a polynomial
variable. Its degree is one, and its Laurent-index dependence is affine. -/
def pairAmplitudePoly (q : Fin 2) (j : ℕ→ℝ) (γ z : E→ℝ)
    (n : ℕ) (x : E) : PairLogPolynomial :=
  MvPolynomial.C (((j n-γ x)*z x:ℝ):ℂ)-
    MvPolynomial.C (γ x:ℂ)*MvPolynomial.X q

lemma pairAmplitudePoly_eval (q : Fin 2) (j : ℕ→ℝ) (γ z : E→ℝ)
    (n : ℕ) (x : E) (l₀ l : ℝ) :
    pairLogEval l₀ l (pairAmplitudePoly q j γ z n x)=
      ((j n-γ x)*z x-(if q=0 then l₀ else l)*γ x:ℝ) := by
  fin_cases q <;> simp [pairAmplitudePoly,pairLogEval] <;> ring

lemma pairAmplitudePoly_degree (q : Fin 2) (j : ℕ→ℝ) (γ z : E→ℝ)
    (n : ℕ) (x : E) : (pairAmplitudePoly q j γ z n x).totalDegree≤1 := by
  unfold pairAmplitudePoly
  apply (totalDegree_sub _ _).trans
  refine max_le (by simp only [totalDegree_C]; omega) ?_
  exact (totalDegree_mul _ _).trans (by simp)

lemma PairFamilyGrowth.neg {U : Set E} (hU : IsOpen U) {p : ℕ→E→PairLogPolynomial}
    (hp : PairFamilyGrowth U p) : PairFamilyGrowth U (fun n x=> -p n x) := by
  have h := (PairFamilyGrowth.constPoly hU (-1)).mul hU hp
  simpa only [neg_one_mul] using h

lemma PairFamilyGrowth.sub {U : Set E} (hU : IsOpen U) {p r : ℕ→E→PairLogPolynomial}
    (hp : PairFamilyGrowth U p) (hr : PairFamilyGrowth U r) :
    PairFamilyGrowth U (fun n x=>p n x-r n x) := by
  simpa only [sub_eq_add_neg] using hp.add hU (hr.neg hU)

lemma pairAmplitudePoly_growth {U : Set E} (hU : IsOpen U)
    (q : Fin 2) (j : ℕ→ℝ) (γ z : E→ℝ)
    (hj : ScalarGeometric (fun n=>(j n:ℂ))) (hγ : ContDiffOn ℝ ∞ γ U)
    (hz : ContDiffOn ℝ ∞ z U) : PairFamilyGrowth U (pairAmplitudePoly q j γ z) := by
  have hγ' : ScalarFamilyGrowth U (fun _ x=>(γ x:ℂ)) :=
    ScalarFamilyGrowth.fixed hU (Complex.ofRealCLM.contDiff.comp_contDiffOn hγ)
  have hz' : ScalarFamilyGrowth U (fun _ x=>(z x:ℂ)) :=
    ScalarFamilyGrowth.fixed hU (Complex.ofRealCLM.contDiff.comp_contDiffOn hz)
  have hj' := ScalarFamilyGrowth.index_const (E:=E) hU hj
  have h1 := (PairFamilyGrowth.C hU hj').sub hU (PairFamilyGrowth.C hU hγ')
  have h2 := h1.mul hU (PairFamilyGrowth.C hU hz')
  have h3 := (PairFamilyGrowth.C hU hγ').mul hU (PairFamilyGrowth.constPoly hU (MvPolynomial.X q))
  have hh := h2.sub hU h3
  apply PairFamilyGrowth.congr hU hh
  intro n x hx
  simp [pairAmplitudePoly,map_mul,map_sub]

/-- Exact polynomial differential part of the amplitude-normalized tag.
Every derivative is a fixed angular direction; the radial-log
shift is polynomial translation rather than a new derivative estimate. -/
def pairTagDifferentialPoly {ι : Type*} [Fintype ι] (dirs : ι→E) (K : ℕ)
    (c : ℕ→E→PairLogPolynomial) (q : Fin 2) (j : ℕ→ℝ) (γ z : E→ℝ)
    (n : ℕ) (x : E) : PairLogPolynomial :=
  let B := pairFamilyTranslate K c q z n
  let G := pairAmplitudePoly q j γ z n
  MvPolynomial.C (-1/2:ℂ) * ∑ a : ι,
    (pairLogWord (2*K) [dirs a,dirs a] B x +
      MvPolynomial.C 2 * pairLogDirectional 1 (dirs a) G x * pairLogDirectional (2*K) (dirs a) B x +
      (pairLogWord 1 [dirs a,dirs a] G x+(pairLogDirectional 1 (dirs a) G x)^2) * c n x)

theorem pairTagDifferentialPoly_growth {U : Set E} (hU : IsOpen U)
    {ι : Type*} [Fintype ι] (dirs : ι→E) (K : ℕ) {c : ℕ→E→PairLogPolynomial}
    (hc : PairFamilyGrowth U c) (q : Fin 2) (j : ℕ→ℝ) (γ z : E→ℝ)
    (hj : ScalarGeometric (fun n=>(j n:ℂ))) (hγ : ContDiffOn ℝ ∞ γ U)
    (hz : ContDiffOn ℝ ∞ z U) :
    PairFamilyGrowth U (pairTagDifferentialPoly dirs K c q j γ z) := by
  let B := pairFamilyTranslate K c q z
  let G := pairAmplitudePoly q j γ z
  have hB : PairFamilyGrowth U B := pairFamilyTranslate_growth hU K hc q hz
  have hG : PairFamilyGrowth U G := pairAmplitudePoly_growth hU q j γ z hj hγ hz
  have hBK (n : ℕ) (x : E) (hx : x∈U) : (B n x).totalDegree≤2*K :=
    pairFamilyTranslate_degree K c q z n x
  have hGK (n : ℕ) (x : E) (hx : x∈U) : (G n x).totalDegree≤1 :=
    pairAmplitudePoly_degree q j γ z n x
  have hB1 (v : E) : PairFamilyGrowth U (fun n=>pairLogDirectional (2*K) v (B n)) :=
    hB.directional hU _ hBK v
  have hG1 (v : E) : PairFamilyGrowth U (fun n=>pairLogDirectional 1 v (G n)) :=
    hG.directional hU _ hGK v
  have hB2 (v : E) : PairFamilyGrowth U (fun n=>pairLogWord (2*K) [v,v] (B n)) :=
    (hB1 v).directional hU _ (fun n x hx=>pairLogDirectional_degree hU _ v _ (hBK n) hx) v
  have hG2 (v : E) : PairFamilyGrowth U (fun n=>pairLogWord 1 [v,v] (G n)) :=
    (hG1 v).directional hU _ (fun n x hx=>pairLogDirectional_degree hU _ v _ (hGK n) hx) v
  exact (PairFamilyGrowth.constPoly hU _).mul hU
    (PairFamilyGrowth.finset_sum hU Finset.univ _ fun a _=>
      ((hB2 (dirs a)).add hU (((PairFamilyGrowth.constPoly hU _).mul hU (hG1 (dirs a))).mul hU
        (hB1 (dirs a)))).add hU (((hG2 (dirs a)).add hU ((hG1 (dirs a)).pow hU 2)).mul hU hc))

end MolecularGround
