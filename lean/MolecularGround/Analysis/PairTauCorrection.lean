module
public import MolecularGround.Analysis.PairCharacteristicTauPolynomial
public import MolecularGround.Analysis.PairGlobalPrimitiveMatch
public import MolecularGround.Analysis.PairAdmissibleAlgebra
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
open Polynomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The separate fixed-log corrections need be evaluated only at a
finite grid. The bounded log degrees then recover all τ at
once on a single positive radius at each angle. -/
theorem exists_tauGridCorrection {V : Set E} (F P : E×ℝ→ℝ→ℂ)
    (K J : ℕ)
    (hF : ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∃ p : Polynomial ℂ,p.natDegree≤K ∧
      ∀ τ : ℝ,F (a,t) τ=p.eval (τ:ℂ))
    (hP : ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∃ p : Polynomial ℂ,p.natDegree≤J ∧
      ∀ τ : ℝ,P (a,t) τ=p.eval (τ:ℂ))
    (hc : ∀ τ,∃ c : E→ℂ,ContDiffOn ℝ ∞ c V ∧
      ∀ a∈V,∃ R>0,∀ t,0<t → t<R → F (a,t) τ=P (a,t) τ+c a) :
    ∃ g : Fin (max K J+1)→E→ℂ,(∀ k,ContDiffOn ℝ ∞ (g k) V) ∧
      ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
        F (a,t) τ=P (a,t) τ+∑ k,τ^k.val • g k a := by
  let M := max K J
  choose c hcs hce using fun n : ℕ=>hc (n:ℝ)
  let g : Fin (M+1)→E→ℂ := fun k a=>(pairTauGrid M (fun τ=>c ⌊τ⌋₊ a)).coeff k
  have hgn (k : Fin (M+1)) : ContDiffOn ℝ ∞ (g k) V := by
    exact pairTauGrid_coeff_smooth M (fun a τ=>c ⌊τ⌋₊ a)
      (fun n _=>by simpa using hcs n) k
  refine ⟨g,hgn,fun a ha=>?_⟩
  obtain ⟨R,hR,hfe⟩ := hF a ha
  obtain ⟨S,hS,hpe⟩ := hP a ha
  choose r hr he using fun n : Fin (M+1)=>hce n.val a ha
  obtain ⟨T,hT,hTr⟩ := JointLaurentSection.finite_common_radius r hr
  refine ⟨min R (min S T),lt_min hR (lt_min hS hT),fun t ht ht' τ=>?_⟩
  obtain ⟨p,hp,hpE⟩ := hfe t ht (ht'.trans_le (min_le_left _ _))
  obtain ⟨q,hq,hqE⟩ := hpe t ht (ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hd : (p-q).natDegree≤M := (Polynomial.natDegree_sub_le _ _).trans (max_le_max hp hq)
  have hcast : ∀ n : ℕ,n∈Finset.range (M+1) →
      c n a=(p-q).eval (n:ℂ) := by
    intro n hn
    let v : Fin (M+1) := ⟨n,Finset.mem_range.1 hn⟩
    have hv := he v t ht (ht'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (hTr v))))
    change F (a,t) (n:ℝ)=P (a,t) (n:ℝ)+c n a at hv
    rw [hpE,hqE] at hv
    simp only [Polynomial.eval_sub,Complex.ofReal_natCast] at hv ⊢
    exact (sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hv)).symm
  have hGrid : pairTauGrid M (fun τ=>c ⌊τ⌋₊ a)=p-q := by
    have hdegree : (p-q).degree < ((Finset.range (M+1)).card:WithBot ℕ) := by
      simp only [Finset.card_range]
      exact lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.1 hd) (by exact_mod_cast Nat.lt_succ_self M)
    have hh := Lagrange.eq_interpolate (s:=Finset.range (M+1)) (v:=fun n : ℕ=>(n:ℂ))
      (f:=p-q) (pairTauGrid_inj M) hdegree
    rw [hh,pairTauGrid,Lagrange.interpolate_apply,Lagrange.interpolate_apply]
    apply Finset.sum_congr rfl
    intro n hn
    have hb := hcast n hn
    rw [show ⌊(n:ℝ)⌋₊=n by simp,hb]
  rw [hpE,hqE]
  have hh := pairTauGrid_eval_sum M (fun τ=>c ⌊τ⌋₊ a) τ
  change (pairTauGrid M (fun τ=>c ⌊τ⌋₊ a)).eval (τ:ℂ)=∑ k,τ^k.val • g k a at hh
  rw [hGrid,Polynomial.eval_sub] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

end MolecularGround
