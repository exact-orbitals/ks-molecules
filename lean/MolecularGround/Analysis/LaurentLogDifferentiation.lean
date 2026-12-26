module
public import MolecularGround.Analysis.LaurentLogEvaluation
open Filter Topology
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace LaurentLogSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma term_bound_on_interval (F : LaurentLogSeries E) {C B a b : ℝ}
    (hC : 0≤C) (hB : 0<B) (ha : 0<a) (hab : a<b)
    (h : ∀ n k, ‖F.coeff n k‖≤C*B^n) :
    ∃ K≥0, ∀ n x, x∈Set.Icc a b → ‖F.term n x‖≤K*(B*b)^n := by
  have hc (k : ℕ) : ContinuousOn (fun x : ℝ => x^F.lower * Real.log x^k) (Set.Icc a b) := by
    intro x hx
    have hx0 : 0<x := ha.trans_le hx.1
    have hz := (hasDerivAt_zpow F.lower x (Or.inl hx0.ne')).continuousAt
    exact (hz.mul ((Real.hasDerivAt_log hx0.ne').continuousAt.pow k)).continuousWithinAt
  choose M hM using fun k => isCompact_Icc.exists_bound_of_continuousOn (hc k)
  let K := C*∑ k∈Finset.range (F.logDegree+1),max 0 (M k)
  have hK : 0≤K := mul_nonneg hC (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  refine ⟨K,hK,fun n x hx=>?_⟩
  have hx0 : 0<x := ha.trans_le hx.1
  have hb : 0<b := ha.trans hab
  unfold term
  calc
    _ ≤ ∑ k∈Finset.range (F.logDegree+1), ‖(x^(F.lower+(n:ℤ))*Real.log x^k) • F.coeff n k‖ := norm_sum_le _ _
    _ ≤ ∑ k∈Finset.range (F.logDegree+1), max 0 (M k) * (C*(B*b)^n) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [zpow_add₀ hx0.ne',zpow_natCast,norm_smul,show x^F.lower*x^n*Real.log x^k=(x^F.lower*Real.log x^k)*x^n by ring,norm_mul,
        show ‖x^n‖=x^n from by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx0.le n)]]
      have h1 : ‖x^F.lower*Real.log x^k‖ ≤ max 0 (M k) := (hM k x hx).trans (le_max_right _ _)
      have h2 : x^n ≤ b^n := pow_le_pow_left₀ hx0.le hx.2 n
      calc
        _ ≤ (max 0 (M k)*b^n)*(C*B^n) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (le_max_left _ _)) (h n k) (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    _ = _ := by rw [←Finset.sum_mul]; unfold K; ring

end LaurentLogSeries
end MolecularGround
