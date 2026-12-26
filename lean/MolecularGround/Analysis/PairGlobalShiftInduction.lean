module
public import MolecularGround.Analysis.PairGlobalCoordinate
open MeasureTheory Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
open PairEndpointExpression
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}
local notation "𝓐" => Config m×Config 1

set_option maxHeartbeats 2000000 in
theorem SecondExpansion.all_globalShift (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (K : ℕ→ℕ) (w : ∀ k,Fin (K k)→R3→ℂ)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    {V : Set 𝓐} (hV : IsOpen V)
    (hVV : V⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m))
    (hu : ∀ a∈V,(pairUnit a.1,pairUnit a.2)∈V)
    (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairBoundedAdmissiblePolynomial V (slow.rate/D) (F k j) 0)
    (hFs : ∀ k j (s t : ℝ),0<s → 0<t → ∀ a r τ,F k j ((s•a.1,t•a.2),r) τ=F k j (a,r) τ)
    (hFc : ∀ k j,HasPairExpansion V D slow.rate (F k j) (fun n a=>E.shiftedLogPoly (w k j) k n a.1 a.2))
    (hFe : ∀ k j,∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F k j (a,t) τ =
        pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly (w k j) k n a.1 a.2) t)
    (hco : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w k j) k n X U) • w k j y)
    (lam : ℝ) : ∀ i j,HasGlobalShift V D slow.rate lam (F i j) := by
  let d := slow.rate
  have hd : 0<d := slow.rate_pos
  have hV' : V⊆pairNonparallel m := hVV.trans inter_subset_right
  have hVC : ∀ a∈V,a.1∈C := fun a ha=>(hVV ha).1.1
  have hFa : ∀ k j,IsPairAdmissiblePolynomial V (d/D) (F k j) 0 := fun k j=>(hF k j).admissible
  have hwLp k j := (hw k j).memLp hs.le
  have hproj (i : ℕ) (φ : R3→ℂ) := pairProjection_bounded w F hF i φ
  have hps (i : ℕ) (φ : R3→ℂ) := pairProjection_homogeneous w F hFs i φ
  have hpunit (i : ℕ) (φ : R3→ℂ) (a : 𝓐) (ha : a∈V) (t τ : ℝ) :
      pairProjection w F i φ ((pairUnit a.1,pairUnit a.2),t) τ=
        pairProjection w F i φ (a,t) τ :=
    hps i φ _ _ (inv_pos.2 (norm_pos_iff.2 (hV' ha).1))
      (inv_pos.2 (norm_pos_iff.2 (hV' ha).2.1)) a t τ
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j
    cases i with
    | zero =>
      obtain ⟨N,J,hJ,_,he,_⟩ := E.exists_leading_shiftPolynomial hD hC hm levels inverse
        (w 0 j) (hwLp 0 j) hVV (F 0 j) (hFa 0 j) (hFe 0 j)
      let g := fun p τ=>∑ k : Fin (N+1),(lam^k.val) • J k p τ
      have hg : IsPairAdmissiblePolynomial V (d/D) g 0 := by
        simpa only [g,Complex.real_smul,Complex.ofReal_pow] using
          (IsPairAdmissiblePolynomial.sum (fun k : Fin (N+1)=>(hJ k).const_mul ((lam:ℂ)^k.val)))
      have hshift : HasGlobalShift V D d lam (F 0 j) := by
        refine ⟨fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) • g p τ,
          phaseShift_admissible hD hd hV hV' lam hg,?_⟩
        intro a ha G hG
        have hm := E.leading_chart_matches hD hC hm levels inverse
          (w 0 j) (hwLp 0 j) hV hVV (F 0 j) (hFa 0 j) (hFe 0 j) ha hG lam
        unfold MatchesRight at hm ⊢
        have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a,0),p.1∈V ∧ p.2<1 :=
          nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
        filter_upwards [hm,hn,self_mem_nhdsWithin] with p hp hpV hp0 τ
        rw [show g (p.1,d/D*(1-p.2)) τ=F 0 j (p.1,d/D*(1-p.2)) (τ+lam) from
          he p.1 hpV.1 _ ⟨mul_pos (div_pos hd hD) (sub_pos.2 hpV.2),
            by nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from hp0)]⟩ τ lam]
        exact hp τ
      exact hshift
    | succ i =>
      classical
      let F' (k : ℕ) (j : Fin (K k)) : 𝓐×ℝ→ℝ→ℂ :=
        if hk : k < i+1 then Classical.choose (ih k hk j) else 0
      have hF' (k : ℕ) (hk : k < i+1) (j : Fin (K k)) :
          IsPairAdmissiblePolynomial V (d/D) (F' k j) 0 := by
        simpa only [F',dite_eq_left hk] using (Classical.choose_spec (ih k hk j)).1
      have hmatch (k : ℕ) (hk : k < i+1) (j : Fin (K k)) (a : 𝓐) (ha : a∈V)
          (G : PairEndpointExpression 𝓐 a) (hG : G.MatchesRight D d 0 (F k j)) :
          G.MatchesRight D d lam (F' k j) := by
        simpa only [F',dite_eq_left hk] using (Classical.choose_spec (ih k hk j)).2 a ha G hG
      have hsource (k : ℕ) (hk : k ≤ i+1) (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
          ∀ a∈V,∃ G : PairEndpointExpression 𝓐 a,
            G.MatchesRight D d 0 (normalizedPairSource mol D d slow.index w F k φ) ∧
            G.MatchesRight D d lam (normalizedPairSource mol D d slow.index w F' k φ) :=
        exists_normalizedSourceShiftCharts w mol hD hd hV hV' hu hC hVC slow.index k
          hφ hs hw F F' hF (fun l hl=>hF' l (hl.trans_le hk)) lam (fun l hl=>hmatch l (hl.trans_le hk))
      have hsourceAd (k : ℕ) (hk : k ≤ i+1) (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
          IsPairAdmissiblePolynomial V (d/D) (normalizedPairSource mol D d slow.index w F' k φ) 0 :=
        normalizedPairSource_admissible w mol hD hd hV hV' hu hC hVC slow.index k hφ hs hw F'
          (fun l hl=>hF' l (hl.trans_le hk))
      have hlevel (φ : R3→ℂ) (hφ : IsBoundState mol (L+1/2*d^2) φ) :
          HasGlobalShift V D d lam (pairProjection w F (i+1) φ) := by
        apply hasGlobalShift_of_levelODE hD hd hV hV' slow.index (i+1) _
          (normalizedPairSource mol D d slow.index w F (i+1) φ)
          (normalizedPairSource mol D d slow.index w F' (i+1) φ)
          (hproj _ _) (hsourceAd _ le_rfl φ hφ.memLp) lam (hsource _ le_rfl φ hφ.memLp)
        intro a ha t ht τ
        rw [pairTransport_eq_unit D d slow.index (i+1) _ (hps _ _) (hV' ha)]
        have h := E.level_projection_ode hD hC hm levels inverse K w hco hs hw hV hV' hVC F hFa hFc
          (i+1) hφ (hu a ha) (pairUnit_norm _ (hV' ha).1) (pairUnit_norm _ (hV' ha).2.1) ht τ
        rw [h]; exact neg_add_cancel _
      let φ := w (i+1) j
      obtain ⟨N,a,ha,ψ,hψ,he⟩ := E.exists_projectionIdentity hD hC hm levels inverse K w hco hs hw
        hV hV' hVC F hFa hFc i φ (hwLp _ _)
      let z := fun j=>∫ y,inner ℂ (φ y) (a j y)
      let P := fun p τ=>∑ j,z j*pairProjection w F (i+1) (a j) p τ
      let Q := pairProjection w F i ψ
      have hP : HasGlobalShift V D d lam P :=
        HasGlobalShift.linearCombination hD hd hV z _ (fun j=>hproj _ _) (fun j=>hlevel (a j) (ha j))
      have hQ : HasGlobalShift V D d lam Q :=
        HasGlobalShift.linearCombination hD hd hV _ _ (hF i) (ih i (Nat.lt_succ_self i))
      have h := HasGlobalShift.of_projectionIdentity hD hd hV hV' slow.index i P Q
        (normalizedPairSource mol D d slow.index w F i ψ) (pairProjection w F (i+1) φ)
        (normalizedPairSource mol D d slow.index w F' i ψ)
        (.sum fun j=>(hproj _ _).const_mul (z j)) (hproj _ _) hP hQ
        (hsourceAd i (Nat.le_succ i) ψ hψ) (hsource i (Nat.le_succ i) ψ hψ) (by
          intro b hb t ht τ
          have hE := he (pairUnit b.1,pairUnit b.2) (hu b hb)
            (pairUnit_norm _ (hV' hb).1) (pairUnit_norm _ (hV' hb).2.1) t ht τ
          simp only [hpunit _ _ b hb] at hE
          unfold P Q
          rw [pairTransport_eq_unit D d slow.index i _ (hps _ _) (hV' hb)]
          exact hE)
      exact h.congr hD hd hV (fun a ha t ht τ=>E.coordinate_eq_projection hD w hwLp hV' F hFa hFc hco
        (i+1) j a ha t ht τ)

end MolecularGround.PairConeInitial
