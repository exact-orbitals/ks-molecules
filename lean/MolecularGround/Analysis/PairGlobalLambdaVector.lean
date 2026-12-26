module
public import MolecularGround.Analysis.PairGlobalLambdaPolynomial
open Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround
open PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

theorem exists_globalLambdaVector {V : Set 𝓐} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hu : ∀ a∈V,(pairUnit a.1,pairUnit a.2)∈V)
    {K : ℕ} (f : Fin K→𝓐×ℝ→ℝ→ℂ)
    (hf : ∀ j,IsPairBoundedAdmissiblePolynomial V (d/D) (f j) 0)
    (hfs : ∀ j (s t : ℝ),0<s → 0<t → ∀ a r τ,f j ((s•a.1,t•a.2),r) τ=f j (a,r) τ)
    (hs : ∀ lam j,HasGlobalShift V D d lam (f j)) :
    ∃ N : ℕ,∃ J : Fin K→Fin (N+1)→𝓐×ℝ→ℝ→ℂ,
      (∀ j k,IsPairAdmissiblePolynomial V (d/D) (J j k) 0) ∧
      (∀ j k (s t : ℝ),0<s → 0<t → ∀ a r τ,J j k ((s•a.1,t•a.2),r) τ=J j k (a,r) τ) ∧
      ∀ lam a,a∈V → ∀ j,∀ G : PairEndpointExpression 𝓐 a,G.MatchesRight D d 0 (f j) →
        G.MatchesRight D d lam (fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) •
          ∑ k : Fin (N+1),lam^k.val • J j k p τ) := by
  classical
  choose n P hP he using fun j=>exists_globalLambdaPolynomial hD hd hV hV' (f j) (hf j) (fun lam=>hs lam j)
  let N := Finset.univ.sup n
  have hN (j : Fin K) : n j≤N := Finset.le_sup (f:=n) (Finset.mem_univ j)
  let Q (j : Fin K) (k : Fin (N+1)) : 𝓐×ℝ→ℝ→ℂ :=
    if hk : k.val < n j+1 then P j ⟨k.val,hk⟩ else 0
  have hQ j k : IsPairAdmissiblePolynomial V (d/D) (Q j k) 0 := by
    unfold Q
    split
    · exact hP _ _
    · exact IsPairAdmissiblePolynomial.of_fintype (ι:=Empty) (n:=fun x=>Empty.elim x) (g:=fun x=>Empty.elim x) (fun x=>nomatch x) (by simp)
  have hsum (j : Fin K) (lam : ℝ) (p : 𝓐×ℝ) (τ : ℝ) :
      (∑ k : Fin (N+1),lam^k.val • Q j k p τ)=∑ k : Fin (n j+1),lam^k.val • P j k p τ := by
    let v : ℕ→ℂ := fun k=>if hk : k < n j+1 then lam^k • P j ⟨k,hk⟩ p τ else 0
    have h₁ : (∑ k : Fin (N+1),lam^k.val • Q j k p τ)=∑ k∈Finset.range (N+1),v k := by
      rw [←Fin.sum_univ_eq_sum_range v]
      apply Finset.sum_congr rfl
      intro k _
      unfold Q v
      split <;> simp_all
    have h₂ : (∑ k : Fin (n j+1),lam^k.val • P j k p τ)=∑ k∈Finset.range (n j+1),v k := by
      rw [←Fin.sum_univ_eq_sum_range v]
      exact Finset.sum_congr rfl fun k _=>by unfold v; rw [dite_eq_left k.isLt]
    rw [h₁,h₂]
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hN j)))
    intro k _ hk
    have hn : ¬ k < n j+1 := fun hn=>hk (Finset.mem_range.2 hn)
    unfold v; rw [dite_eq_right hn]
  let J (j : Fin K) (k : Fin (N+1)) (p : 𝓐×ℝ) (τ : ℝ) :=
    Q j k ((pairUnit p.1.1,pairUnit p.1.2),p.2) τ
  refine ⟨N,J,fun j k=>(hQ j k).comp_unit hV hV' hu,?_,?_⟩
  · intro j k s t hs ht a r τ
    simp only [J,pairUnit_smul hs,pairUnit_smul ht]
  · intro lam a ha j H hH
    let b := (pairUnit a.1,pairUnit a.2)
    obtain ⟨K',M,G,_,hG,_⟩ := exists_coherentEndpointCharts hD hd hV (hf j)
    have hg0 := (hG b (hu a ha)).compUnit (hV' ha)
    let G' := (G b).compAngle (analyticAt_pairUnit_prod (hV' ha))
    have hg0' : G'.MatchesRight D d 0 (f j) := by
      unfold MatchesRight at hg0 ⊢
      have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a,0),p.1∈V :=
        nhdsWithin_le_nhds ((hV.preimage continuous_fst).mem_nhds ha)
      filter_upwards [hg0,hn] with p hp hpV τ
      rw [←hfs j _ _ (inv_pos.2 (norm_pos_iff.2 (hV' hpV).1))
        (inv_pos.2 (norm_pos_iff.2 (hV' hpV).2.1)) p.1 _ τ]
      exact hp τ
    have hg := (he j lam b (hu a ha) (G b) (hG b (hu a ha))).compUnit (hV' ha)
    have hg' : G'.MatchesRight D d lam (fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) •
          ∑ k : Fin (N+1),lam^k.val • J j k p τ) := by
      unfold MatchesRight at hg ⊢
      have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a,0),p.1∈V :=
        nhdsWithin_le_nhds ((hV.preimage continuous_fst).mem_nhds ha)
      filter_upwards [hg,hn] with p hp hpV τ
      simp only [J,hsum]
      have he := hp τ
      rw [pairPhaseResidue_unit (hV' hpV)] at he
      exact he
    exact hg0'.same_shift hH hg'
end MolecularGround
