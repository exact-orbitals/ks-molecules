module
public import MolecularGround.Analysis.PairWeakTransportSum
open MeasureTheory Filter Topology MvPolynomial Set
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma real_inner_eq_smul (a : ℝ) (z : ℂ) : inner ℂ (a:ℂ) z=a • z := by
  simp [RCLike.inner_apply,Complex.real_smul,mul_comm]

theorem SecondExpansion.higher_weak_unshifted (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (K : ℕ→ℕ) (w : ∀ k,Fin (K k)→R3→ℂ)
    (hco : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w k j) k n X U) • w k j y)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    {V : Set (Config m×Config 1)} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hVC : ∀ a∈V,a.1∈C)
    (F : ∀ k,Fin (K k)→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (slow.rate/D) (F k j) 0)
    (hFc : ∀ k j,HasPairExpansion V D slow.rate (F k j) (fun n a=>E.shiftedLogPoly (w k j) k n a.1 a.2))
    (i : ℕ) {a : Config m×Config 1} (ha : a∈V) (hX : ‖a.1‖=1) (hU : ‖a.2‖=1)
    (η : R3→ℝ) (hη : IsTest η) {t : ℝ} (ht : t∈Ioo 0 (slow.rate/D)) (τ : ℝ) :
    (∑ j,(∫ y,(mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) • w (i+1) j y)*F (i+1) j (a,t) τ) +
    (∑ j,(∫ y,η y • w i j y)*pairTransport D slow.rate slow.index i (F i j) (a,t) τ) +
    (∫ y,η y • pairSource mol D slow.rate slow.index w F i (a,t) τ y)=0 := by
  let d := slow.rate
  let g : R3→ℝ := fun y=>mol.oneElectron η y-(L+1/2*d^2)*η y
  let φ : R3→ℂ := fun y=>(η y:ℂ)
  let ψ : R3→ℂ := fun y=>(g y:ℂ)
  have hηlp : MemLp η 2 volume := hη.memLp
  have hglp : MemLp g 2 volume := by
    simpa only [g,sub_eq_add_neg,neg_mul] using hη.memLp_oneElectron mol (-(L+1/2*d^2))
  have hφ : MemLp φ 2 volume := Complex.ofRealCLM.comp_memLp' hηlp
  have hψ : MemLp ψ 2 volume := Complex.ofRealCLM.comp_memLp' hglp
  have hwLp k j := (hw k j).memLp hs.le
  have hProj := E.projected_coordinate_sum (i+1) (w (i+1)) (hwLp (i+1)) ψ hψ (F (i+1)) (hFc (i+1)) ha
    (fun n l₀ l=>hco (i+1) n l₀ l a.1 a.2 (hV' ha).2.1)
  have hTrans := E.projected_transport_sum hD hC hm levels inverse i (w i) (hwLp i) φ hφ hV hV' hVC
    (F i) (hF i) (hFc i) ha hX hU (fun n l₀ l=>hco i n l₀ l a.1 a.2 (hV' ha).2.1)
  have hSrc := E.projected_source_sum hD hC hm i K w hco hs hw hφ hV hV' hVC F hF hFc ha hX hU
  let R (p : (Config m×Config 1)×ℝ) (τ : ℝ) : ℂ :=
    (∑ j,(∫ y,g y • w (i+1) j y)*F (i+1) j p τ) +
    (∑ j,(∫ y,η y • w i j y)*pairTransport D d slow.index i (F i j) p τ) +
    (∫ y,η y • pairSource mol D d slow.index w F i p τ y)
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,R (a,t) τ=0 := by
    filter_upwards [hProj,hTrans,hSrc] with t hP hT hS τ
    have hsum := ((hP τ).add (hT τ)).add (hS τ)
    have hzero (n : ℕ) : pairCharacteristicTerm D d τ
        (fun n=>E.shiftedLogPoly ψ (i+1) n a.1 a.2) n t+
      (t^n:ℝ) • (∫ y,inner ℂ (φ y) (E.shiftedTransport i n (pairCharacteristicInnerLog D d τ t)
        (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y)))+
      (t^n:ℝ) • (∫ y,inner ℂ (φ y) (E.shiftedLower i n (pairCharacteristicInnerLog D d τ t)
        (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y)))=0 := by
      have he := E.shifted_weak_identity hD.ne' hC hm levels inverse i n (pairCharacteristicInnerLog D d τ t)
        (pairCharacteristicOuterLog D d τ t) hX hU (hVC _ ha) (hV' ha).2.1 η hη
      rw [pairCharacteristicTerm]
      rw [shiftedLogPoly,E.projectedLogPoly_eval ψ hψ]
      simp only [ψ,φ,real_inner_eq_smul]
      rw [show (∫ y,η y • (E.shiftedTransport i n (pairCharacteristicInnerLog D d τ t)
          (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y)+
        E.shiftedLower i n (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y))) =
        (∫ y,η y • E.shiftedTransport i n (pairCharacteristicInnerLog D d τ t)
          (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y))+
        (∫ y,η y • E.shiftedLower i n (pairCharacteristicInnerLog D d τ t)
          (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y)) from ?_] at he
      · change (↑t)^n * (∫ y,(mol.oneElectron η y-(L+1/2*d^2)*η y) • E.doubleCoeff (i+1) n (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y)) + _ + _ = 0
        rw [he]
        simp only [smul_add,smul_neg,Complex.real_smul,Complex.ofReal_pow]
        ring
      · -- The transport and lower source are square-integrable coefficients.
        have htransport := E.shiftedTransport_memLp i n (pairCharacteristicInnerLog D d τ t)
          (pairCharacteristicOuterLog D d τ t) a.1 a.2
        have hlower := E.shiftedLower_memLp hD.ne' hC hm levels inverse i n
          (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) (hVC _ ha) (hV' ha).2.1 hX hU
        simp only [smul_add]
        exact integral_add (L2Limit.integrable_smul hηlp htransport) (L2Limit.integrable_smul hηlp hlower)
    have hsum0 := hsum
    rw [show _ = (fun _ : ℕ=>(0:ℂ)) from funext hzero] at hsum0
    have hz := hsum0.unique (hasSum_zero (α:=ℂ) (β:=ℕ))
    have hp : Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d))≠0 := Real.exp_ne_zero _
    have hz' : Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) • R (a,t) τ=0 := by
      simpa only [ψ,φ,real_inner_eq_smul,R,smul_add] using hz
    exact (smul_eq_zero.1 hz').resolve_left hp
  obtain ⟨S,hS,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  have hAdm : IsPairAdmissiblePolynomial V (d/D) R 0 := by
    have h1 := IsPairAdmissiblePolynomial.sum (fun j=>(hF (i+1) j).const_mul (∫ y,g y • w (i+1) j y))
    have h2 : IsPairAdmissiblePolynomial V (d/D) (fun p τ=>∑ j,
      (∫ y,η y • w i j y)*pairTransport D d slow.index i (F i j) p τ) 0 :=
      .sum fun j=>((hF i j).reducedTransport hD slow.rate_pos slow.index i hV hV').const_mul _ |>.congr
        fun a ha t ht τ=>by rw [pairTransport_eq_reduced hD slow.rate_pos _ _ _ _ ht.2]
    have h3 := (integral_inner_pairSource (mol:=mol) (i:=i) (w:=w) (F:=F) hC hD slow.rate_pos hV hV' hVC hs
      (fun k _ j=>hw k j) (fun k _ j=>hF k j) slow.index hφ).1
    simpa only [φ,real_inner_eq_smul,R] using (h1.add h2).add h3
  let p := min S (d/D)/2
  have hp : p∈Ioo 0 (d/D) := by
    dsimp [p]
    have hmin : 0 < min S (d/D) := lt_min hS (div_pos slow.rate_pos hD)
    exact ⟨by linarith,by linarith [min_le_right S (d/D)]⟩
  have hpS : p<S := by
    dsimp [p]
    have hmin : 0 < min S (d/D) := lt_min hS (div_pos slow.rate_pos hD)
    linarith [min_le_left S (d/D)]
  have hvan : (fun t=>R (a,t) τ)=ᶠ[𝓝 p] fun _=>0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p∈Ioo 0 S from ⟨hp.1,hpS⟩)] with t ht
    exact he ht τ
  exact (show AnalyticOnNhd ℝ (fun t=>R (a,t) τ) (Ioo 0 (d/D)) from
    fun t ht=>hAdm.analyticAt_radial ha ht τ).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _=>analyticAt_const) isPreconnected_Ioo hp hvan ht

end MolecularGround.PairConeInitial
