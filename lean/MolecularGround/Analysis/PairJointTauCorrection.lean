module
public import MolecularGround.Analysis.PairJointPrimitiveCorrection
public import MolecularGround.Analysis.PairTauCorrection
public import MolecularGround.Analysis.PairFamilySource

open Filter Topology Metric Polynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_jointTauGridCorrection {V : Set E} (B : E→E×ℝ→ℝ→ℂ) (P : E×ℝ→ℝ→ℂ)
    (K J : ℕ)
    (hB : ∀ a∈V,∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a,0),IsRealPolynomial K (B a p))
    (hP : ∀ a∈V,∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a,0),IsRealPolynomial J (P p))
    (hc : ∀ τ,∃ c : E→ℂ,ContDiffOn ℝ ∞ c V ∧
      ∀ a∈V,∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a,0),B a p τ=P p τ+c p.1) :
    ∃ g : Fin (max K J+1)→E→ℂ,(∀ k,ContDiffOn ℝ ∞ (g k) V) ∧
      ∀ a∈V,∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a,0),∀ τ,
        B a p τ=P p τ+∑ k,τ^k.val • g k p.1 := by
  let M := max K J
  choose c hcs hce using fun n : ℕ=>hc (n:ℝ)
  let g : Fin (M+1)→E→ℂ := fun k a=>(pairTauGrid M (fun τ=>c ⌊τ⌋₊ a)).coeff k
  have hgn (k : Fin (M+1)) : ContDiffOn ℝ ∞ (g k) V := by
    exact pairTauGrid_coeff_smooth M (fun a τ=>c ⌊τ⌋₊ a)
      (fun n _=>by simpa using hcs n) k
  refine ⟨g,hgn,fun a ha=>?_⟩
  have hgrid := eventually_all.2 (fun n : Fin (M+1)=>hce n.val a ha)
  filter_upwards [hB a ha,hP a ha,hgrid] with p hp hq he τ
  obtain ⟨P₁,hP₁,hP₁e⟩ := hp
  obtain ⟨P₂,hP₂,hP₂e⟩ := hq
  have hd : (P₁-P₂).natDegree≤M := (Polynomial.natDegree_sub_le _ _).trans (max_le_max hP₁ hP₂)
  have hcast : ∀ n : ℕ,n∈Finset.range (M+1) →
      c n p.1=(P₁-P₂).eval (n:ℂ) := by
    intro n hn
    let v : Fin (M+1) := ⟨n,Finset.mem_range.1 hn⟩
    have hv := he v
    change B a p (n:ℝ)=P p (n:ℝ)+c n p.1 at hv
    rw [hP₁e,hP₂e] at hv
    simp only [Polynomial.eval_sub,Complex.ofReal_natCast] at hv ⊢
    exact (sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hv)).symm
  have hGrid : pairTauGrid M (fun τ=>c ⌊τ⌋₊ p.1)=P₁-P₂ := by
    have hdegree : (P₁-P₂).degree < ((Finset.range (M+1)).card:WithBot ℕ) := by
      simp only [Finset.card_range]
      exact lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.1 hd) (by exact_mod_cast Nat.lt_succ_self M)
    have hh := Lagrange.eq_interpolate (s:=Finset.range (M+1)) (v:=fun n : ℕ=>(n:ℂ))
      (f:=P₁-P₂) (pairTauGrid_inj M) hdegree
    rw [hh,pairTauGrid,Lagrange.interpolate_apply,Lagrange.interpolate_apply]
    apply Finset.sum_congr rfl
    intro n hn
    rw [show ⌊(n:ℝ)⌋₊=n by simp,hcast n hn]
  rw [hP₁e,hP₂e]
  have hh := pairTauGrid_eval_sum M (fun τ=>c ⌊τ⌋₊ p.1) τ
  change (pairTauGrid M (fun τ=>c ⌊τ⌋₊ p.1)).eval (τ:ℂ)=∑ k,τ^k.val • g k p.1 at hh
  rw [hGrid,Polynomial.eval_sub] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

end MolecularGround
