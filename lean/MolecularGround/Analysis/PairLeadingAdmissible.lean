module
public import MolecularGround.Analysis.PairAdmissibleSection
public import MolecularGround.Analysis.PairNonparallelTube
public import MolecularGround.Analysis.PairPhysicalFactorShift
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- Reduced leading factor: the angular-dependent fractional power
is removed, leaving only integer Laurent powers and the analytic unit. -/
def pairLeadingReducedFactor {m : ℕ} (D d : ℝ) (j : ℕ)
    (p : (Config m×Config 1)×ℝ) : ℝ :=
  (1-D*p.2/d)^(-(j:ℤ))*pairPhaseRegularUnit D d p.1 p.2

lemma pairLeadingReducedFactor_analyticAt {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j : ℕ)
    {a : Config m×Config 1} (ha : a∈pairNonparallel m)
    {t : ℝ} (ht : 0≤t) (ht' : t<d/D) :
    AnalyticAt ℝ (pairLeadingReducedFactor D d j) (a,t) := by
  obtain ⟨δ,hδ,hTube⟩ := pairNonparallel_tube ha
  let l := (-1:ℝ)
  let r := d/D+1
  have h0 : (0:ℝ)∈Set.Ioo l r := ⟨by norm_num [l],by dsimp [r]; positivity⟩
  have hT : d/D∈Set.Ioo l r := ⟨lt_trans (by norm_num [l] : l<0) (div_pos hd hD),by dsimp [r]; linarith⟩
  have htI : t∈Set.Ioo l r := ⟨h0.1.trans_le ht,ht'.trans hT.2⟩
  have h := pairPhaseRegularUnit_joint_analyticAt hD hδ h0 hT a
    (fun b hb s _=>hTube b hb s) t htI
  have hu : 0<1-D*t/d := by
    rw [sub_pos,div_lt_iff₀ hd,one_mul]
    have hh := (lt_div_iff₀ hD).1 ht'
    linarith
  have huA : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>1-D*p.2/d) (a,t) :=
    analyticAt_const.sub ((analyticAt_const.mul ((ContinuousLinearMap.snd ℝ (Config m×Config 1) ℝ).analyticAt _)).div analyticAt_const hd.ne')
  have hz : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>(1-D*p.2/d)^(-(j:ℤ))) (a,t) := huA.zpow hu.ne'
  exact hz.mul h

lemma pairPhaseRegularUnit_endpoint_analyticAt {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) {a : Config m×Config 1}
    (ha : a∈pairNonparallel m) :
    AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>
      pairPhaseRegularUnit D d p.1 ((d/D)*(1-p.2))) (a,0) := by
  obtain ⟨δ,hδ,hTube⟩ := pairNonparallel_tube ha
  let l := (-1:ℝ)
  let r := d/D+1
  have h0 : (0:ℝ)∈Set.Ioo l r := ⟨by norm_num [l],by dsimp [r]; positivity⟩
  have hT : d/D∈Set.Ioo l r := ⟨lt_trans (by norm_num [l] : l<0) (div_pos hd hD),by dsimp [r]; linarith⟩
  have h := pairPhaseRegularUnit_joint_analyticAt hD hδ h0 hT a
    (fun b hb s _=>hTube b hb s) (d/D) hT
  have hpath : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>(p.1,(d/D)*(1-p.2))) (a,0) :=
    ((ContinuousLinearMap.fst ℝ (Config m×Config 1) ℝ).analyticAt _).prod
      (analyticAt_const.mul (analyticAt_const.sub ((ContinuousLinearMap.snd ℝ (Config m×Config 1) ℝ).analyticAt _)))
  exact AnalyticAt.comp (f:=fun p : (Config m×Config 1)×ℝ=>(p.1,(d/D)*(1-p.2)))
    (g:=fun p : (Config m×Config 1)×ℝ=>pairPhaseRegularUnit D d p.1 p.2)
    (by simpa using h) hpath

lemma pairPhaseRegularUnit_endpoint_complex_analyticAt {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) {a : Config m×Config 1} (ha : a∈pairNonparallel m) :
    AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>
      (pairPhaseRegularUnit D d p.1 ((d/D)*(1-p.2)):ℂ)) (a,0) := by
  let f : (Config m×Config 1)×ℝ→ℝ := fun p=>pairPhaseRegularUnit D d p.1 ((d/D)*(1-p.2))
  have hf : AnalyticAt ℝ f (a,0) := pairPhaseRegularUnit_endpoint_analyticAt hD hd ha
  have hg : AnalyticAt ℝ (fun x : ℝ=>(x:ℂ)) (f (a,0)) := Complex.ofRealCLM.analyticAt _
  exact hg.comp hf

set_option maxHeartbeats 600000 in
/-- The leading scalar reduced kernel times any smooth angular
coefficient is admissible with no negative powers at ratio zero. -/
theorem pairLeadingReduced_admissible {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j : ℕ) {V : Set (Config m×Config 1)}
    (hV : IsOpen V) (hnp : V⊆pairNonparallel m)
    (c : Config m×Config 1→ℂ) (hc : ContDiffOn ℝ ∞ c V) :
    IsPairAdmissibleRatio V (d/D) (fun p=> (pairLeadingReducedFactor D d j p:ℂ)*c p.1) 0 := by
  let α : Fin 2→(Config m×Config 1)→ℝ :=
    fun k a=>if k=0 then (c a).re else (c a).im
  let h (k : Fin 2) (p : (Config m×Config 1)×ℝ) : ℂ :=
    if k=0 then (pairLeadingReducedFactor D d j p:ℂ)
    else (pairLeadingReducedFactor D d j p:ℂ)*Complex.I
  let g (k : Fin 2) (p : (Config m×Config 1)×ℝ) : ℂ :=
    if k=0 then (pairPhaseRegularUnit D d p.1 ((d/D)*(1-p.2)):ℂ)
    else (pairPhaseRegularUnit D d p.1 ((d/D)*(1-p.2)):ℂ)*Complex.I
  have hâ (a : Config m×Config 1) (ha : a∈V) (k : Fin 2) : ContDiffAt ℝ ∞ (α k) a := by
    have hh := (hc a ha).contDiffAt (hV.mem_nhds ha)
    fin_cases k
    · exact Complex.reCLM.contDiff.contDiffAt.comp a hh
    · exact Complex.imCLM.contDiff.contDiffAt.comp a hh
  have hha (a : Config m×Config 1) (ha : a∈V) (t : ℝ) (ht : 0≤t) (ht' : t<d/D) (k : Fin 2) :
      AnalyticAt ℝ (h k) (a,t) := by
    have hh := Complex.ofRealCLM.analyticAt (pairLeadingReducedFactor D d j (a,t))
    have hhh := hh.comp (pairLeadingReducedFactor_analyticAt hD hd j (hnp ha) ht ht')
    fin_cases k
    · exact hhh
    · exact hhh.mul analyticAt_const
  have hga (a : Config m×Config 1) (ha : a∈V) (k : Fin 2) : AnalyticAt ℝ (g k) (a,0) := by
    have hhh := pairPhaseRegularUnit_endpoint_complex_analyticAt hD hd (hnp ha)
    fin_cases k
    · exact hhh
    · exact hhh.mul analyticAt_const
  have heq (p : (Config m×Config 1)×ℝ) :
      (pairLeadingReducedFactor D d j p:ℂ)*c p.1=∑ k,α k p.1 • h k p := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2)≠0 := by decide
    simp only [α,h,if_pos rfl,if_neg h10,Complex.real_smul]
    conv_lhs => rw [←Complex.re_add_im (c p.1)]
    ring
  refine ⟨?_,?_,?_⟩
  · intro a ha t ht
    exact ⟨2,α,h,hâ a ha, hha a ha t ht.1.le ht.2,Filter.Eventually.of_forall heq⟩
  · intro a ha
    let G : JointLaurentSection (Config m×Config 1) ℂ a :=
      ⟨2,α,hâ a ha,h,hha a ha 0 le_rfl (div_pos hd hD),fun _=>0,fun _=>0⟩
    refine ⟨G,fun _=>le_rfl,1,by norm_num,fun b v hb hv hv' =>?_⟩
    simpa [G,JointLaurentSection.eval] using heq (b,v)
  · intro a ha
    let G : JointLaurentSection (Config m×Config 1) ℂ a :=
      ⟨2,α,hâ a ha,g,hga a ha,fun _=>-(j:ℤ),fun _=>0⟩
    refine ⟨-(j:ℤ),G,fun _=>le_rfl,1,by norm_num,fun b v hb hv hv' =>?_⟩
    have he : 1-D*(d/D*(1-v))/d=v := by field_simp [hD.ne',hd.ne']; ring
    change (pairLeadingReducedFactor D d j (b,d/D*(1-v)):ℂ)*c b=G.eval b v
    rw [heq (b,d/D*(1-v))]
    unfold JointLaurentSection.eval
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    have h10 : (1 : Fin 2)≠0 := by decide
    simp only [G,α,h,g,pairLeadingReducedFactor,he,if_pos rfl,if_neg h10,pow_zero,mul_one,Complex.real_smul,Complex.ofReal_mul]
    ring
end MolecularGround
