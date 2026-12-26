module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
open MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

abbrev PairLogPolynomial := MvPolynomial (Fin 2) ℂ

lemma pairMonomialDegree_add_one (m : Fin 2→₀ℕ) (k : Fin 2) :
    (m+Finsupp.single k 1).sum (fun _ e=>e)=m.sum (fun _ e=>e)+1 := by
  rw [Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_single_index (by simp)]

/-- Logarithmic differentiation cannot raise total degree. -/
lemma pairPDeriv_degree_le (p : PairLogPolynomial) (k : Fin 2) :
    (pderiv k p).totalDegree≤p.totalDegree := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  have hc := mem_support_iff.1 hm
  rw [coeff_pderiv] at hc
  have hm' := mem_support_iff.2 (left_ne_zero_of_mul hc)
  have h := le_totalDegree hm'
  rw [pairMonomialDegree_add_one] at h
  exact Nat.le_of_succ_le h

/-- Nonresonant (a+b∂) leaves the highest logarithmic degree intact.
One uses the coefficient of a highest-degree monomial, where the
derivative contribution is necessarily zero. -/
lemma pairLogDegree_le_of_transport (p : PairLogPolynomial) (k : Fin 2)
    (a b : ℂ) (ha : a≠0) :
    p.totalDegree≤(a • p+b • pderiv k p).totalDegree := by
  classical
  by_cases hp : p.support.Nonempty
  · obtain ⟨m,hm,hdeg⟩ := Finset.exists_mem_eq_sup _ hp (fun m=>m.sum fun _ e=>e)
    have hd : p.totalDegree=m.sum (fun _ e=>e) := hdeg
    have hz : p.coeff (m+Finsupp.single k 1)=0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change p.totalDegree<(m+Finsupp.single k 1).sum (fun _ e=>e)
      rw [pairMonomialDegree_add_one,←hd]
      omega
    have hmem : m∈(a • p+b • pderiv k p).support := by
      rw [mem_support_iff,MvPolynomial.coeff_add,coeff_smul,coeff_smul,coeff_pderiv,hz,zero_mul,smul_zero,add_zero,smul_eq_mul]
      exact mul_ne_zero ha (mem_support_iff.1 hm)
    rw [hd]
    exact le_totalDegree hmem
  · have hz : p.support=∅ := Finset.not_nonempty_iff_eq_empty.1 hp
    simp [totalDegree,hz]

/-- A regular-singular logarithmic recurrence has a uniform degree bound,
once the forcing does. The finite initial block includes the single
resonance n=i, so the degree of its arbitrary solution is included. -/
theorem pairLogDegree_uniform (c g : ℕ→PairLogPolynomial) (d D : ℂ)
    (hd : d≠0) (r i : ℕ) (u : ℕ→ℂ)
    (K : ℕ) (hg : ∀ n,(g n).totalDegree≤K)
    (hinit : ∀ n ≤ i,(c n).totalDegree≤K)
    (hrec : ∀ n > i,
      (d*((n:ℂ)-i)) • c n+d • pderiv 0 (c n) =
      g n+D • (((r+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) -
        ∑ k∈Finset.range (n-1),u (n-k-1) • c k) :
    ∀ n,(c n).totalDegree≤K := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ i
    · exact hinit n hn
    · have hn' : i<n := by omega
      have hne : d*((n:ℂ)-i)≠0 := mul_ne_zero hd (sub_ne_zero.2 (by exact_mod_cast (show n≠i by omega)))
      refine (pairLogDegree_le_of_transport (c n) 0 (d*((n:ℂ)-i)) d hne).trans ?_
      rw [hrec n hn']
      have h1 := ih (n-1) (by omega)
      have h2 : ((((r+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1)))).totalDegree≤K :=
        (totalDegree_sub _ _).trans (max_le ((totalDegree_smul_le _ _).trans h1) ((pairPDeriv_degree_le _ _).trans h1))
      have h3 : (∑ k∈Finset.range (n-1),u (n-k-1) • c k).totalDegree≤K := by
        apply totalDegree_finsetSum_le
        intro k hk
        exact (totalDegree_smul_le _ _).trans (ih k (by have := Finset.mem_range.1 hk; omega))
      exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (hg n) ((totalDegree_smul_le _ _).trans h2))) h3)

end MolecularGround
