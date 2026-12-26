module
public import MolecularGround.Analysis.PairGlobalShift
open Filter Topology Metric Set
@[expose] public noncomputable section
namespace MolecularGround
open PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

def localChartPhysical {a₀ : Config m × Config 1} (G : PairEndpointExpression 𝓐 a₀)
    (D d lam : ℝ) (p : 𝓐×ℝ) (τ : ℝ) : ℂ :=
  Real.exp (lam*pairPhaseResidue D d p.1) • G.shifted lam (p.1,1-p.2/(d/D)) τ

lemma localChartPhysical_matches {a₀ : Config m × Config 1} (G : PairEndpointExpression 𝓐 a₀)
    {D d : ℝ} (hD : 0<D) (hd : 0<d) (lam : ℝ) :
    G.MatchesRight D d lam (localChartPhysical G D d lam) := by
  unfold MatchesRight
  exact .of_forall fun p τ=>by
    unfold localChartPhysical
    rw [show 1-d/D*(1-p.2)/(d/D)=p.2 by field_simp [hD.ne',hd.ne'];ring]

/-- The projected level ODE has a global shifted solution.
The only source input is the paired lower source and its
common endpoint-chart relation at λ=0 and λ. -/
theorem hasGlobalShift_of_levelODE {V : Set 𝓐} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (r i : ℕ)
    (f S S' : 𝓐×ℝ→ℝ→ℂ)
    (hf : IsPairBoundedAdmissiblePolynomial V (d/D) f 0)
    (hS' : IsPairAdmissiblePolynomial V (d/D) S' 0)
    (lam : ℝ)
    (hsource : ∀ a∈V,∃ H : PairEndpointExpression 𝓐 a,
      H.MatchesRight D d 0 S ∧ H.MatchesRight D d lam S')
    (hode : ∀ a∈V,∀ t∈Ioo 0 (d/D),∀ τ,pairTransport D d r i f (a,t) τ+S (a,t) τ=0) :
    HasGlobalShift V D d lam f := by
  obtain ⟨K,M,G,hK,hG,hcoh⟩ := exists_coherentEndpointCharts hD hd hV hf
  let S₀ : 𝓐×ℝ→ℝ→ℂ := fun p τ=>Real.exp (-(lam*pairPhaseResidue D d p.1)) • (-S' p τ)
  have hS0 : IsPairAdmissiblePolynomial V (d/D) S₀ 0 := by
    have h := phaseShift_admissible hD hd hV hV' (-lam) (hS'.const_mul (-1:ℂ))
    simpa only [S₀,neg_mul,neg_one_mul,one_mul] using h
  have hder (a : 𝓐) (ha : a∈V) :
      ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a,0),∀ τ,
        HasDerivAt (fun u=>(G a).shifted lam (p.1,u) τ/
          (pairReducedFactor D d r i (p.1,d/D*(1-u)):ℂ))
          ((-(d/D):ℝ) • (pairReducedPrimitiveWeight D d r i (p.1,d/D*(1-p.2)) • S₀ (p.1,d/D*(1-p.2)) τ)) p.2 := by
    obtain ⟨H,hH,hH'⟩ := hsource a ha
    let L := (G a).transportExpr D d r i (hV' ha)
    let f' := localChartPhysical (G a) D d lam
    have hL : L.MatchesRight D d 0 (pairTransport D d r i f) :=
      (hG a ha).transport hD hd (hV' ha) r i
    have hL' : L.MatchesRight D d lam (pairTransport D d r i f') :=
      (localChartPhysical_matches (G a) hD hd lam).transport hD hd (hV' ha) r i
    have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a,0),p.1∈V ∧ p.2<1 :=
      nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
    have hzero : ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a,0),
        ∀ τ,(fun p τ=>pairTransport D d r i f p τ+S p τ) (p.1,d/D*(1-p.2)) τ=0 := by
      filter_upwards [hn,self_mem_nhdsWithin] with p hp hp0 τ
      exact hode p.1 hp.1 _ ⟨mul_pos (div_pos hd hD) (sub_pos.2 hp.2),
        by nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from hp0)]⟩ τ
    have hshift := (hL.add hH).transfer_zero (hL'.add hH') hzero
    filter_upwards [hshift,hn,self_mem_nhdsWithin,(G a).deriv_shifted_uniform 0] with p hp hpV hp0 hdiff τ
    let T := d/D
    have hT : 0<T := div_pos hd hD
    let t := T*(1-p.2)
    let b := p.1
    have ht : t∈Ioo 0 T := ⟨mul_pos hT (sub_pos.2 hpV.2),
      by dsimp [t];nlinarith [mul_pos hT (show 0<p.2 from hp0)]⟩
    have harg : 1-t/T=p.2 := by dsimp [t];field_simp [hT.ne'];ring
    have hchart : DifferentiableAt ℝ (fun s=>f' (b,s) τ) t := by
      have he : DifferentiableAt ℝ (fun s : ℝ=>(b,1-s/T)) t := by fun_prop
      have hbase : DifferentiableAt ℝ (fun q=>(G a).shifted lam q τ) (b,1-t/T) := by
        rw [harg]
        exact (hdiff τ lam).1
      have h₁ : DifferentiableAt ℝ (fun s=>(G a).shifted lam (b,1-s/T) τ) t := DifferentiableAt.comp (g:=fun q=>(G a).shifted lam q τ) (f:=fun s=>(b,1-s/T)) t hbase he
      exact h₁.const_smul (Real.exp (lam*pairPhaseResidue D d b))
    have hEq : pairTransport D d r i f' (b,t) τ= -S' (b,t) τ := eq_neg_of_add_eq_zero_left (hp τ)
    have hprim := pairReducedPrimitive_hasDerivAt hD hd r i (hV' hpV.1) ht τ hchart hEq
    have hdu : HasDerivAt (fun u=>T*(1-u)) (-T) p.2 := by
      convert (hasDerivAt_const p.2 T).sub ((hasDerivAt_id p.2).const_mul T) using 1
      · funext x; simp [id_eq];ring
      · ring
    have h₁ := hprim.scomp p.2 hdu
    have hfun : (fun u=>f' (b,T*(1-u)) τ/(pairReducedFactor D d r i (b,T*(1-u)):ℂ)) =
        fun u=>Real.exp (lam*pairPhaseResidue D d b) •
          ((G a).shifted lam (b,u) τ/(pairReducedFactor D d r i (b,T*(1-u)):ℂ)) := by
      funext u
      unfold f' localChartPhysical
      rw [show 1-T*(1-u)/T=u by field_simp [hT.ne'];ring]
      simp only [Complex.real_smul,mul_div_assoc]
    change HasDerivAt (fun u=>f' (b,T*(1-u)) τ/(pairReducedFactor D d r i (b,T*(1-u)):ℂ)) _ p.2 at h₁
    rw [hfun] at h₁
    have h₂ := h₁.const_smul (Real.exp (-(lam*pairPhaseResidue D d b)))
    have hav : Real.exp (-(lam*pairPhaseResidue D d b))*Real.exp (lam*pairPhaseResidue D d b)=1 := by
      rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    convert h₂ using 1
    · funext u
      simp only [Pi.smul_apply,smul_smul,hav,one_smul]
      rfl
    · simp only [S₀,smul_smul,b,t,T]
      congr 1
      ring
  obtain ⟨F,hF,hFe⟩ := exists_primitiveReturn hD hd r i hV hV' G K
    (fun a ha j=>(hK a ha j).1) lam (hcoh lam) S₀ hS0 hder
  refine ⟨fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) • F p τ,
    phaseShift_admissible hD hd hV hV' lam hF,fun a ha H hH=>?_⟩
  have hmatch : (G a).MatchesRight D d lam (fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) • F p τ) := by
    unfold MatchesRight
    filter_upwards [hFe a ha] with p hp τ
    rw [hp τ]
  exact (hG a ha).same_shift hH hmatch

end MolecularGround
