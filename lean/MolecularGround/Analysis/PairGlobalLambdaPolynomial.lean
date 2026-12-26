module
public import MolecularGround.Analysis.PairGlobalShiftInduction
open Filter Topology Set Polynomial
@[expose] public noncomputable section
namespace MolecularGround
open PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

lemma PairEndpointExpression.shifted_lambda_polynomial {a₀ : Config m×Config 1}
    (G : PairEndpointExpression 𝓐 a₀) {K M : ℕ}
    (hK : ∀ j,G.tauPower j≤K ∧ G.logPower j≤M) (p : 𝓐×ℝ) (τ : ℝ) :
    IsRealPolynomial (K+M) (fun lam=>G.shifted lam p τ) := by
  classical
  let Q : Polynomial ℂ := ∑ j : Fin G.size,
    Polynomial.C ((G.angular j p.1*p.2^G.power j) • G.analytic j p) *
      (Polynomial.X+Polynomial.C (τ:ℂ))^G.tauPower j *
      (Polynomial.X+Polynomial.C (Real.log p.2:ℂ))^G.logPower j
  refine ⟨Q,?_,fun x=>?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    have hpow (x : ℂ) (n : ℕ) : ((Polynomial.X+Polynomial.C x)^n).natDegree≤n := by
      have h1 : (Polynomial.X+Polynomial.C x).natDegree≤1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n h1)
    apply Polynomial.natDegree_mul_le_of_le
    · exact (Polynomial.natDegree_mul_le_of_le (m:=0) (by rw [Polynomial.natDegree_C]) ((hpow _ _).trans (hK j).1)).trans (by simp)
    · exact (hpow _ _).trans (hK j).2
  · simp only [Q,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,shifted,eval,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add]
    exact Finset.sum_congr rfl fun j _=>by ring

/-- Exact interpolation of the normalized simultaneous-log return.
Only finitely many returns are used, and the same finite degree
works uniformly on the restricted angular cone. -/
theorem exists_globalLambdaPolynomial {V : Set 𝓐} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (f : 𝓐×ℝ→ℝ→ℂ) (hf : IsPairBoundedAdmissiblePolynomial V (d/D) f 0)
    (hs : ∀ lam,HasGlobalShift V D d lam f) :
    ∃ N : ℕ,∃ J : Fin (N+1)→𝓐×ℝ→ℝ→ℂ,
      (∀ k,IsPairAdmissiblePolynomial V (d/D) (J k) 0) ∧
      ∀ lam a,a∈V → ∀ G : PairEndpointExpression 𝓐 a,G.MatchesRight D d 0 f →
        G.MatchesRight D d lam (fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) •
          ∑ k : Fin (N+1),lam^k.val • J k p τ) := by
  classical
  obtain ⟨K,M,G,hK,hG,_⟩ := exists_coherentEndpointCharts hD hd hV hf
  let N := K+M
  choose g hg hge using hs
  let F (k : ℝ) (p : 𝓐×ℝ) (τ : ℝ) := Real.exp (-((k:ℝ)*pairPhaseResidue D d p.1)) • g k p τ
  have hF (k : ℝ) : IsPairAdmissiblePolynomial V (d/D) (F k) 0 := by
    simpa only [F,neg_mul] using phaseShift_admissible hD hd hV hV' (-(k:ℝ)) (hg k)
  let J (k : Fin (N+1)) (p : 𝓐×ℝ) (τ : ℝ) :=
    (pairTauGrid N (fun lam=>F lam p τ)).coeff k.val
  have hJ (k : Fin (N+1)) : IsPairAdmissiblePolynomial V (d/D) (J k) 0 := by
    let z (j : Fin (N+1)) := (Lagrange.basis (Finset.range (N+1)) (fun n : ℕ=>(n:ℂ)) j.val).coeff k.val
    have he : J k=fun p τ=>∑ j : Fin (N+1), z j*F j.val p τ := by
      funext p τ
      unfold J pairTauGrid
      rw [Lagrange.interpolate_apply]
      simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
      change _ = ∑ j : Fin (N+1),(Lagrange.basis (Finset.range (N+1)) (fun n : ℕ=>(n:ℂ)) j.val).coeff k.val*F j.val p τ
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>(Lagrange.basis (Finset.range (N+1)) (fun n : ℕ=>(n:ℂ)) j).coeff k.val*F j p τ)]
      exact Finset.sum_congr rfl fun j _=>by simp only [mul_comm]
    rw [he]
    exact .sum fun j=>(hF j).const_mul _
  refine ⟨N,J,hJ,fun lam a ha H hH=>?_⟩
  have hmatch : ∀ k : Fin (N+1),(G a).MatchesRight D d (k:ℝ) (g k) :=
    fun k=>hge k a ha (G a) (hG a ha)
  have hmatch' : ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a,0),∀ (k : Fin (N+1)) τ,
      F k (p.1,d/D*(1-p.2)) τ=(G a).shifted k p τ := by
    have h := eventually_all.2 (fun k : Fin (N+1)=>hmatch k)
    filter_upwards [h] with p hp k τ
    have he := hp k τ
    change g k (p.1,d/D*(1-p.2)) τ=Real.exp ((k:ℝ)*pairPhaseResidue D d p.1) • (G a).shifted k p τ at he
    unfold F
    rw [he,smul_smul,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]
  have hfinal : (G a).MatchesRight D d lam (fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) •
        ∑ k : Fin (N+1),lam^k.val • J k p τ) := by
    unfold MatchesRight
    filter_upwards [hmatch'] with p hp τ
    congr 1
    rw [←pairTauGrid_eval_sum]
    have hgrid : pairTauGrid N (fun x=>F x (p.1,d/D*(1-p.2)) τ)=
        pairTauGrid N (fun x=>(G a).shifted x p τ) := by
      unfold pairTauGrid
      rw [Lagrange.interpolate_apply,Lagrange.interpolate_apply]
      apply Finset.sum_congr rfl
      intro k hk
      simp only []
      rw [show F (k:ℝ) (p.1,d/D*(1-p.2)) τ=(G a).shifted (k:ℝ) p τ from hp ⟨k,Finset.mem_range.1 hk⟩ τ]
    rw [hgrid]
    obtain ⟨q,hq,hqe⟩ := (G a).shifted_lambda_polynomial (hK a ha) p τ
    exact pairTauGrid_eval N _ q hq hqe lam
  exact (hG a ha).same_shift hH hfinal

end MolecularGround
