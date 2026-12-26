module
public import Mathlib.LinearAlgebra.Lagrange
public import MolecularGround.Analysis.PairQuotientFamily
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
open Polynomial

/-- Polynomial interpolation at the K+1 distinct real (complex-valued)
nodes 0,...,K. This is exact, not a numerical interpolation. -/
def pairTauGrid (K : ℕ) (f : ℝ→ℂ) : Polynomial ℂ :=
  Lagrange.interpolate (Finset.range (K+1)) (fun n : ℕ=>(n:ℂ)) (fun n=>f n)

lemma pairTauGrid_inj (K : ℕ) :
    Set.InjOn (fun n : ℕ=>(n:ℂ)) (↑(Finset.range (K+1)) : Set ℕ) := by
  intro x _ y _ h
  change (x:ℂ)=(y:ℂ) at h
  exact_mod_cast h

lemma pairTauGrid_degree (K : ℕ) (f : ℝ→ℂ) :
    (pairTauGrid K f).natDegree≤K := by
  have h := Lagrange.degree_interpolate_lt (s:=Finset.range (K+1))
    (v:=fun n : ℕ=>(n:ℂ)) (fun n=>f n) (pairTauGrid_inj K)
  have h' : (pairTauGrid K f).degree < ((K+1:ℕ):WithBot ℕ) := by
    simpa [pairTauGrid] using h
  apply Polynomial.natDegree_le_of_degree_le
  apply (Polynomial.degree_le_iff_coeff_zero _ _).2
  intro n hn
  exact (Polynomial.degree_lt_iff_coeff_zero _ _).1 h' n (by exact_mod_cast hn)

lemma pairTauGrid_eval (K : ℕ) (f : ℝ→ℂ) (p : Polynomial ℂ)
    (hp : p.natDegree≤K) (he : ∀ τ : ℝ,f τ=p.eval (τ:ℂ)) :
    ∀ τ : ℝ,(pairTauGrid K f).eval (τ:ℂ)=f τ := by
  intro τ
  have hd : p.degree < ((Finset.range (K+1)).card:WithBot ℕ) := by
    simp only [Finset.card_range]
    exact lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.1 hp) (by exact_mod_cast Nat.lt_succ_self K)
  have h := Lagrange.eq_interpolate (s:=Finset.range (K+1)) (v:=fun n : ℕ=>(n:ℂ))
    (f:=p) (pairTauGrid_inj K) hd
  have hh : p=pairTauGrid K f := by
    rw [h,pairTauGrid]
    congr 1
    funext n
    simpa only [Complex.ofReal_natCast] using (he (n:ℝ)).symm
  rw [←hh,he]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pairTauGrid_coeff_smooth {V : Set E} (K : ℕ) (f : E→ℝ→ℂ)
    (h : ∀ n∈Finset.range (K+1),ContDiffOn ℝ ∞ (fun a=>f a n) V) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun a=>(pairTauGrid K (f a)).coeff k) V := by
  have he : (fun a=>(pairTauGrid K (f a)).coeff k)=
      fun a=>∑ n∈Finset.range (K+1),f a n *
        (Lagrange.basis (Finset.range (K+1)) (fun n : ℕ=>(n:ℂ)) n).coeff k := by
    funext a
    rw [pairTauGrid,Lagrange.interpolate_apply]
    simp [Polynomial.coeff_C_mul]
  rw [he]
  apply ContDiffOn.sum
  intro n hn
  exact (h n hn).mul contDiffOn_const

/-- Coefficient expansion of the exact interpolating polynomial with
one common finite degree. -/
lemma pairTauGrid_eval_sum (K : ℕ) (f : ℝ→ℂ) (τ : ℝ) :
    (pairTauGrid K f).eval (τ:ℂ)=∑ k : Fin (K+1),τ^k.val • (pairTauGrid K f).coeff k := by
  let p := pairTauGrid K f
  have hP : p=∑ k∈Finset.range (K+1),Polynomial.C (p.coeff k)*Polynomial.X^k := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    have hp : p.natDegree≤K := pairTauGrid_degree K f
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) (fun k _ hn=>by
      have hk : p.natDegree<k := by by_contra! hh; exact hn (Finset.mem_range.2 (by omega))
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk])
  conv_lhs => rw [show pairTauGrid K f=p from rfl,hP]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>τ^k • (pairTauGrid K f).coeff k)]
  change (Polynomial.evalRingHom (τ:ℂ)) (∑ k∈Finset.range (K+1),Polynomial.C (p.coeff k)*Polynomial.X^k) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change Polynomial.eval (τ:ℂ) (Polynomial.C (p.coeff k)*Polynomial.X^k)=_
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Complex.real_smul,Complex.ofReal_pow]
  change p.coeff k * (τ:ℂ)^k = (τ:ℂ)^k * p.coeff k
  ring

end MolecularGround
