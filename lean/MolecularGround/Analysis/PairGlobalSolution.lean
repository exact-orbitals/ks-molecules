module
public import MolecularGround.Analysis.PairGlobalLambdaVector
public import MolecularGround.Analysis.PairSecondRemoval
public import MolecularGround.Analysis.PairInnerSeries
open MeasureTheory Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
open PairEndpointExpression
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}
local notation "𝓐" => Config m×Config 1

set_option maxHeartbeats 2000000 in
theorem SecondExpansion.hasSingleSolution (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) :
    HasSingleSolution mol (L+1/2*slow.rate^2) := by
  obtain ⟨K₀,hK,hKV,V,hVV,hV,hVs,huK,φ,hφ,τ₀,a₀,ha₀,hne⟩ :=
    E.exists_compact_nonzeroLeading hC hm levels inverse
  let d := slow.rate
  have hd : 0<d := slow.rate_pos
  have hV' : V⊆pairNonparallel m := hVV.trans inter_subset_right
  have hVC : ∀ a∈V,a.1∈C := fun a ha=>(hVV ha).1.1
  have hu (a : 𝓐) (ha : a∈V) : (pairUnit a.1,pairUnit a.2)∈V :=
    hVs a ha _ _ (inv_pos.2 (norm_pos_iff.2 (hV' ha).1))
      (inv_pos.2 (norm_pos_iff.2 (hV' ha).2.1))
  obtain ⟨s,hs,h⟩ := E.exists_boundedVector hD hC hm levels inverse hK hKV hVV huK
  choose K w hw F hF hFs hco hFe hsum using h
  have hFa (i : ℕ) (j : Fin (K i)) : IsPairAdmissiblePolynomial V (d/D) (F i j) 0 := (hF i j).admissible
  have hwW (i : ℕ) (j : Fin (K i)) : HasWeight s (w i j) := (hw i j).2.1.1
  have hwLp (i : ℕ) (j : Fin (K i)) : MemLp (w i j) 2 volume := (hwW i j).memLp hs.le
  have hFc (i : ℕ) (j : Fin (K i)) : HasPairExpansion V D d (F i j) (fun n a=>E.shiftedLogPoly (w i j) i n a.1 a.2) := by
    obtain ⟨N,_,hn,hg⟩ := E.allOrderGrowth hD.ne' hC hm levels inverse i (w i j) (hwLp i j)
    exact ⟨⟨N,fun n a ha=>hn n a (hVV ha).1⟩,fun a ha=>⟨hg a (hVV ha).1 [],hFe i j a ha⟩⟩
  have hshift := E.all_globalShift hD hC hm levels inverse K w hs hwW hV hVV hu F hF hFs hFc hFe hco
  choose N J hJ hJs hJe using fun i=>exists_globalLambdaVector hD hd hV hV' hu (F i) (hF i) (hFs i)
    (fun lam j=>hshift lam i j)
  let G (lam : ℝ) (i : ℕ) (j : Fin (K i)) (p : 𝓐×ℝ) (τ : ℝ) :=
    Real.exp (lam*pairPhaseResidue D d p.1) • ∑ k : Fin (N i+1),lam^k.val • J i j k p τ
  have hG (lam : ℝ) (i : ℕ) (j : Fin (K i)) : IsPairAdmissiblePolynomial V (d/D) (G lam i j) 0 := by
    apply phaseShift_admissible hD hd hV hV' lam
    simpa only [Complex.real_smul,Complex.ofReal_pow] using
      (IsPairAdmissiblePolynomial.sum (fun k : Fin (N i+1)=>(hJ i j k).const_mul ((lam:ℂ)^k.val)))
  have hchart (i : ℕ) (j : Fin (K i)) (a : 𝓐) (ha : a∈V) :
      ∃ H : PairEndpointExpression 𝓐 a,H.MatchesRight D d 0 (F i j) := by
    obtain ⟨_,_,H,_,hH,_⟩ := exists_coherentEndpointCharts hD hd hV (hF i j)
    exact ⟨H a,hH a ha⟩
  have hlead (j : Fin (K 0)) (a : 𝓐) (ha : a∈V) (t : ℝ) (ht : t∈Ioo 0 (d/D)) (τ lam : ℝ) :
      (∑ k : Fin (N 0+1),lam^k.val • J 0 j k (a,t) τ)=F 0 j (a,t) (τ+lam) := by
    obtain ⟨N₀,P,hP,_,he,_⟩ := E.exists_leading_shiftPolynomial hD hC hm levels inverse
      (w 0 j) (hwLp 0 j) hVV (F 0 j) (hFa 0 j) (hFe 0 j)
    let P' := fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) • ∑ k : Fin (N₀+1),lam^k.val • P k p τ
    have hP' : IsPairAdmissiblePolynomial V (d/D) P' 0 := by
      apply phaseShift_admissible hD hd hV hV' lam
      simpa only [Complex.real_smul,Complex.ofReal_pow] using
        (IsPairAdmissiblePolynomial.sum (fun k : Fin (N₀+1)=>(hP k).const_mul ((lam:ℂ)^k.val)))
    have hcommon (b : 𝓐) (hb : b∈V) :
        ∃ H : PairEndpointExpression 𝓐 b,H.MatchesRight D d lam (G lam 0 j) ∧ H.MatchesRight D d lam P' := by
      obtain ⟨H,hH⟩ := hchart 0 j b hb
      refine ⟨H,hJe 0 lam b hb j H hH,?_⟩
      have hh := E.leading_chart_matches hD hC hm levels inverse
        (w 0 j) (hwLp 0 j) hV hVV (F 0 j) (hFa 0 j) (hFe 0 j) hb hH lam
      unfold MatchesRight at hh ⊢
      have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (b,0),p.1∈V ∧ p.2<1 :=
        nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hb,by norm_num⟩)
      filter_upwards [hh,hn,self_mem_nhdsWithin] with p hp hpV hp0 τ
      unfold P'
      rw [he p.1 hpV.1 _ ⟨mul_pos (div_pos hd hD) (sub_pos.2 hpV.2),
        by nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from hp0)]⟩ τ lam]
      exact hp τ
    have hEq := globalShift_uniqueOn hD hd (hG lam 0 j) hP' hcommon a ha t ht τ
    apply smul_right_injective ℂ (Real.exp_ne_zero (lam*pairPhaseResidue D d a))
    change G lam 0 j (a,t) τ = Real.exp (lam*pairPhaseResidue D d a) • F 0 j (a,t) (τ+lam)
    rw [hEq]
    simp only [P',he a ha t ht τ lam]
  have hzero (j : Fin (K 0)) (a : 𝓐) (ha : a∈V) (t : ℝ) (ht : t∈Ioo 0 (d/D)) (τ : ℝ) :
      J 0 j 0 (a,t) τ=F 0 j (a,t) τ := by
    have he := hlead j a ha t ht τ 0
    rw [Finset.sum_eq_single (0:Fin (N 0+1))] at he
    · simpa using he
    · intro k _ hk
      have hk' : k.val≠0 := fun h=>hk (Fin.ext h)
      simp [zero_pow hk']
    · simp
  have heq (lam : ℝ) : IsPairSolution mol D d (L+1/2*d^2) slow.index V w (G lam) := by
    refine ⟨?_,?_⟩
    · intro η hη a ha t ht τ
      simp only [G,hlead _ a ha t ht τ lam]
      exact E.leading_shift_weak hD hC hm levels inverse (w 0) (hwLp 0) (hco 0) hVV
        (F 0) (hFa 0) (hFe 0) ha ht τ lam η hη
    · intro i η hη a ha hX hU t ht τ
      have hc (a : 𝓐) (ha : a∈V) : ∃ H : ∀ k,Fin (K k)→PairEndpointExpression 𝓐 a,
          (∀ k j,(H k j).MatchesRight D d 0 (F k j)) ∧
          (∀ k j,(H k j).MatchesRight D d lam (G lam k j)) := by
        choose H hH using fun k j=>hchart k j a ha
        exact ⟨H,hH,fun k j=>hJe k lam a ha j (H k j) (hH k j)⟩
      have h := E.shifted_higher_equation hD hC hm levels inverse K w hco hs hwW hV hV' hVC
        F (G lam) hFa (hG lam) hFc lam hc i η hη a ha hX hU t ht τ
      simpa only [pairSource,add_assoc] using h
  let c (j : Fin (K 0)) (a : 𝓐) (τ : ℝ) := pairLogEval 0 τ (E.shiftedLogPoly (w 0 j) 0 0 a.1 a.2)
  have hc (j : Fin (K 0)) (a : 𝓐) (ha : a∈V) (τ : ℝ) :
      Tendsto (fun t=>J 0 j 0 (a,t) τ) (𝓝[>] 0) (𝓝 (c j a τ)) := by
    obtain ⟨N₀,P,_,_,he,hlim⟩ := E.exists_leading_shiftPolynomial hD hC hm levels inverse
      (w 0 j) (hwLp 0 j) hVV (F 0 j) (hFa 0 j) (hFe 0 j)
    apply (hlim a ha τ).congr'
    filter_upwards [Ioo_mem_nhdsGT (div_pos hd hD)] with t ht
    rw [hzero j a ha t ht τ]
    have h := he a ha t ht τ 0
    rw [Finset.sum_eq_single (0:Fin (N₀+1))] at h
    · simpa using h
    · intro k _ hk
      have hk' : k.val≠0 := fun h=>hk (Fin.ext h)
      simp [zero_pow hk']
    · simp
  have hne' : ∃ a∈V,∃ τ y,∑ j,c j a τ*w 0 j y≠0 := by
    obtain ⟨y,hy⟩ := E.leading_coordinate_nonzero (w 0) (hco 0) φ hφ.memLp (hVV ha₀).1.2 τ₀ hne
    exact ⟨a₀,ha₀,τ₀,y,hy⟩
  exact hasSingleSolution_of_isPairSolution hm hD hd hV hV'
    (fun s t hs ht a ha=>hVs a ha s t hs ht) (fun a ha=>hC.separated _ (hVC a ha)) hs hw
    hJ hJs heq (fun j a ha t ht τ lam=>by rw [hlead j a ha t ht τ lam,hzero j a ha t ht (τ+lam)])
    hc hne'

end MolecularGround.PairConeInitial
