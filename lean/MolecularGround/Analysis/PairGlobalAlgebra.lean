module
public import MolecularGround.Analysis.PairGlobalSourceShift
open Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround
open PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

theorem HasGlobalShift.linearCombination {ι : Type*} [Fintype ι]
    {V : Set 𝓐} {D d lam : ℝ} (hD : 0<D) (hd : 0<d) (hV : IsOpen V)
    (z : ι→ℂ) (f : ι→𝓐×ℝ→ℝ→ℂ)
    (hf : ∀ j,IsPairBoundedAdmissiblePolynomial V (d/D) (f j) 0)
    (hs : ∀ j,HasGlobalShift V D d lam (f j)) :
    HasGlobalShift V D d lam (fun p τ=>∑ j,z j*f j p τ) := by
  choose g hg he using hs
  refine ⟨fun p τ=>∑ j,z j*g j p τ,.sum fun j=>(hg j).const_mul _,?_⟩
  intro a ha H hH
  have hchart (j : ι) : ∃ G : PairEndpointExpression 𝓐 a,G.MatchesRight D d 0 (f j) := by
    obtain ⟨K,M,G,_,hG,_⟩ := exists_coherentEndpointCharts hD hd hV (hf j)
    exact ⟨G a,hG a ha⟩
  choose G hG using hchart
  have h₀ := MatchesRight.sum (fun j=>(hG j).constMul (z j))
  have h₁ := MatchesRight.sum (fun j=>(he j a ha (G j) (hG j)).constMul (z j))
  exact h₀.same_shift hH h₁

theorem HasGlobalShift.of_projectionIdentity {V : Set 𝓐} {D d lam : ℝ}
    (hD : 0<D) (hd : 0<d) (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (r i : ℕ)
    (P Q S X S' : 𝓐×ℝ→ℝ→ℂ)
    (hP : IsPairBoundedAdmissiblePolynomial V (d/D) P 0)
    (hQ : IsPairBoundedAdmissiblePolynomial V (d/D) Q 0)
    (hP' : HasGlobalShift V D d lam P)
    (hQ' : HasGlobalShift V D d lam Q)
    (hS' : IsPairAdmissiblePolynomial V (d/D) S' 0)
    (hsource : ∀ a∈V,∃ H : PairEndpointExpression 𝓐 a,H.MatchesRight D d 0 S ∧ H.MatchesRight D d lam S')
    (heq : ∀ a∈V,∀ t∈Ioo 0 (d/D),∀ τ,
      X (a,t) τ=P (a,t) τ-(pairTransport D d r i Q (a,t) τ+S (a,t) τ)) :
    HasGlobalShift V D d lam X := by
  obtain ⟨p,hp,hpe⟩ := hP'
  obtain ⟨q,hq,hqe⟩ := hQ'
  have ht : IsPairAdmissiblePolynomial V (d/D) (pairTransport D d r i q) 0 :=
    (hq.reducedTransport hD hd r i hV hV').congr
      fun a ha t ht τ=>pairTransport_eq_reduced hD hd _ _ _ _ ht.2 _
  let x := fun p₀ τ=>p p₀ τ-(pairTransport D d r i q p₀ τ+S' p₀ τ)
  have hx : IsPairAdmissiblePolynomial V (d/D) x 0 := by
    simpa only [x,sub_eq_add_neg,neg_one_mul] using hp.add ((ht.add hS').const_mul (-1:ℂ))
  refine ⟨x,hx,fun a ha H hH=>?_⟩
  obtain ⟨KP,MP,GP,_,hGP,_⟩ := exists_coherentEndpointCharts hD hd hV hP
  obtain ⟨KQ,MQ,GQ,_,hGQ,_⟩ := exists_coherentEndpointCharts hD hd hV hQ
  obtain ⟨GS,hGS,hGS'⟩ := hsource a ha
  have h₀ := (hGP a ha).sub (((hGQ a ha).transport hD hd (hV' ha) r i).add hGS)
  have h₁ := (hpe a ha (GP a) (hGP a ha)).sub
    (((hqe a ha (GQ a) (hGQ a ha)).transport hD hd (hV' ha) r i).add hGS')
  have hH₀ : ((GP a).sub (((GQ a).transportExpr D d r i (hV' ha)).add GS)).MatchesRight D d 0 X := by
    unfold MatchesRight at h₀ ⊢
    have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a,0),p.1∈V ∧ p.2<1 :=
      nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
    filter_upwards [h₀,hn,self_mem_nhdsWithin] with u hu huV hu0 τ
    rw [heq u.1 huV.1 _ ⟨mul_pos (div_pos hd hD) (sub_pos.2 huV.2),
      by nlinarith [mul_pos (div_pos hd hD) (show 0<u.2 from hu0)]⟩]
    exact hu τ
  exact hH₀.same_shift hH h₁

end MolecularGround
