module
public import MolecularGround.Analysis.PairWordJets
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of a fixed-degree log polynomial commutes with
angular differentiation on the open set, by its exact finite grid. -/
lemma pairLogDirectional_eval {U : Set E} (hU : IsOpen U) (K : ℕ)
    (p : E→PairLogPolynomial) (hp : PairLogSmooth U p)
    (hK : ∀ x∈U,(p x).totalDegree≤K) (l₀ l : ℝ) (v : E) {x : E} (hx : x∈U) :
    pairLogEval l₀ l (pairLogDirectional K v p x) =
      fderiv ℝ (fun y=>pairLogEval l₀ l (p y)) x v := by
  have h : (fun y=>pairLogEval l₀ l (p y))=ᶠ[𝓝 x] fun y=>
      ∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),
        (p y).coeff (pairLogMonomial a b)*(l₀:ℂ)^a*(l:ℂ)^b := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact pairLogEval_grid _ (hK y hy) l₀ l
  rw [h.fderiv_eq]
  have hd (a b : ℕ) : DifferentiableAt ℝ (fun y=>(p y).coeff (pairLogMonomial a b)) x :=
    ((hp _).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hs (a b : ℕ) : DifferentiableAt ℝ (fun y=>(p y).coeff (pairLogMonomial a b)*(l₀:ℂ)^a*(l:ℂ)^b) x :=
    ((hd a b).mul (differentiableAt_const _)).mul (differentiableAt_const _)
  rw [fderiv_fun_sum (A:=fun a y=>∑ b∈Finset.range (K+1),
      (p y).coeff (pairLogMonomial a b)*(l₀:ℂ)^a*(l:ℂ)^b)
    (fun a _=>DifferentiableAt.fun_sum fun b _=>hs a b)]
  simp only [ContinuousLinearMap.sum_apply]
  rw [pairLogEval_grid _ (pairLogDirectional_degree hU K v p hK hx)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [fderiv_fun_sum (A:=fun b y=>(p y).coeff (pairLogMonomial a b)*(l₀:ℂ)^a*(l:ℂ)^b) (fun b _=>hs a b)]
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro b hb
  rw [pairLogDirectional_coeff hU K v p hK hx]
  unfold pairLogDirectionalCoeff
  have he : (fun y=>(p y).coeff (pairLogMonomial a b)*(l₀:ℂ)^a*(l:ℂ)^b) =
      fun y=>(p y).coeff (pairLogMonomial a b)*((l₀:ℂ)^a*(l:ℂ)^b) := by funext y; ring
  rw [he,fderiv_mul_const (hd a b)]
  simp [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm]

end MolecularGround
