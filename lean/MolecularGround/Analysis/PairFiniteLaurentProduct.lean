module
public import MolecularGround.Analysis.PairLaurentExtract
public import MolecularGround.Analysis.PairGeneratingBounds
public import MolecularGround.Analysis.PairJetGrowth
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- A finite log sum of products of analytic radial multipliers
and smooth angular power-series coefficient families. -/
def pairFiniteLaurentCoeff (c : ι→ℕ→E→ℂ) (h : ι→E×ℝ→ℂ)
    (logPow : ι→ℕ) (n k : ℕ) (a : E) : ℂ :=
  ∑ j, if logPow j=k then
    pairCrossConvolution (fun n=>complexRadialTaylor (h j) n a) (fun n=>c j n a) n
    else 0

private lemma smooth_finset_product {α : Type*} [DecidableEq α] {a : E} (s : Finset α) (g : α→E→ℂ)
    (hg : ∀ j∈s,ContDiffAt ℝ ∞ (g j) a) : ContDiffAt ℝ ∞ (fun a=>∑ j∈s,g j a) a := by
  induction s using Finset.induction_on with
  | empty=>simpa using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E=>(0:ℂ)) a)
  | insert j s hj ih=>
    simp only [Finset.sum_insert hj]
    exact (hg j (Finset.mem_insert_self _ _)).add (ih fun k hk=>hg k (Finset.mem_insert_of_mem hk))

lemma pairFiniteLaurentCoeff_smooth (c : ι→ℕ→E→ℂ) (h : ι→E×ℝ→ℂ)
    (logPow : ι→ℕ) {a : E} (hc : ∀ j n,ContDiffAt ℝ ∞ (c j n) a)
    (hh : ∀ j,AnalyticAt ℝ (h j) (a,0)) (n k : ℕ) :
    ContDiffAt ℝ ∞ (pairFiniteLaurentCoeff c h logPow n k) a := by
  classical
  unfold pairFiniteLaurentCoeff
  apply smooth_finset_product
  intro j _
  by_cases he : logPow j=k
  · simp only [if_pos he,pairCrossConvolution]
    apply smooth_finset_product
    intro b _
    exact (complexRadialTaylor_smooth (hh j) _).mul (hc j _)
  · simp only [if_neg he]
    exact contDiffAt_const

lemma pairFiniteLaurentCoeff_log_zero (c : ι→ℕ→E→ℂ) (h : ι→E×ℝ→ℂ)
    (logPow : ι→ℕ) (K : ℕ) (hK : ∀ j,logPow j≤K) (n k : ℕ) (hk : K<k) (a : E) :
    pairFiniteLaurentCoeff c h logPow n k a=0 := by
  unfold pairFiniteLaurentCoeff
  apply Finset.sum_eq_zero
  intro j _
  simp [ne_of_lt ((hK j).trans_lt hk)]

lemma exists_common_bound {B F : ι→ℝ} (hB : ∀ j,0<B j) (hF : ∀ j,0<F j) :
    ∃ M>0,(∀ j,B j≤M) ∧ ∀ j,F j≤M := by
  have hb := Finset.sum_nonneg (s:=(Finset.univ:Finset ι)) (fun i _=>(hB i).le)
  have hf := Finset.sum_nonneg (s:=(Finset.univ:Finset ι)) (fun i _=>(hF i).le)
  refine ⟨1+∑ j,B j+∑ j,F j,by linarith,fun j=>?_,fun j=>?_⟩
  · linarith [Finset.single_le_sum (f:=B) (fun i _=>(hB i).le) (Finset.mem_univ j)]
  · linarith [Finset.single_le_sum (f:=F) (fun i _=>(hF i).le) (Finset.mem_univ j)]

lemma pairFiniteLaurentCoeff_geometric (c : ι→ℕ→E→ℂ) (h : ι→E×ℝ→ℂ)
    (logPow : ι→ℕ) (a : E)
    (hc : ∀ j,ScalarGeometric (fun n=>c j n a))
    (hh : ∀ j,AnalyticAt ℝ (h j) (a,0)) :
    ∃ C≥0,∃ B>0,∀ n k,‖pairFiniteLaurentCoeff c h logPow n k a‖≤C*B^n := by
  choose A hA B hB hc using hc
  choose U hU F hF ht using fun j=>complexRadialTaylor_geometric (hh j)
  obtain ⟨M,hM,hBM,hFM⟩ := exists_common_bound hB hF
  have hg (j : ι) (n : ℕ) :
      ‖pairCrossConvolution (fun n=>complexRadialTaylor (h j) n a) (fun n=>c j n a) n‖≤
        (U j*A j)*(2*M)^n :=
    pairCrossConvolution_geometric _ _ (hU j).le (hA j).le hM
      (fun n=>(ht j n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hF j).le (hFM j) n) (hU j).le))
      (fun n=>(hc j n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB j).le (hBM j) n) (hA j).le)) n
  refine ⟨∑ j,U j*A j,Finset.sum_nonneg (fun j _=>mul_nonneg (hU j).le (hA j).le),2*M,by positivity,fun n k=>?_⟩
  unfold pairFiniteLaurentCoeff
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact hg j n
  · simp only [norm_zero]
    exact mul_nonneg (mul_nonneg (hU j).le (hA j).le) (pow_nonneg (by linarith) _)

/-- Quotient coefficients at a fixed Laurent lower power. -/
def pairFiniteLaurentSeries (c : ι→ℕ→E→ℂ) (h : ι→E×ℝ→ℂ)
    (logPow : ι→ℕ) (pmin : ℤ) (K : ℕ) (hK : ∀ j,logPow j≤K) (a : E)
    (hc : ∀ j,ScalarGeometric (fun n=>c j n a)) (hh : ∀ j,AnalyticAt ℝ (h j) (a,0)) :
    LaurentLogSeries ℂ where
  lower := pmin
  logDegree := K
  coeff := fun n k=>pairFiniteLaurentCoeff c h logPow n k a
  log_zero := fun n _ hk=>pairFiniteLaurentCoeff_log_zero c h logPow K hK n _ hk a
  geometric := pairFiniteLaurentCoeff_geometric c h logPow a hc hh

end MolecularGround
