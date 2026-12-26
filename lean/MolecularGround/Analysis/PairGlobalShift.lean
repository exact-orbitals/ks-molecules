module
public import MolecularGround.Analysis.PairLeadingChartMatch
public import MolecularGround.Analysis.PairProjectedDecomposition
open Filter Topology Metric Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1
open PairEndpointExpression

/-- A return of the simultaneous two-log shift on the
whole ratio interval. The shifted value includes its physical
angular phase multiplier. All right charts agree. -/
def HasGlobalShift (V : Set 𝓐) (D d lam : ℝ) (f : 𝓐×ℝ→ℝ→ℂ) : Prop :=
  ∃ g : 𝓐×ℝ→ℝ→ℂ,IsPairAdmissiblePolynomial V (d/D) g 0 ∧
    ∀ a∈V,∀ G : PairEndpointExpression 𝓐 a,G.MatchesRight D d 0 f → G.MatchesRight D d lam g

lemma phaseShift_admissible {V : Set 𝓐} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (lam : ℝ)
    {f : 𝓐×ℝ→ℝ→ℂ} (hf : IsPairAdmissiblePolynomial V (d/D) f 0) :
    IsPairAdmissiblePolynomial V (d/D) (fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) • f p τ) 0 := by
  simpa only [zero_add] using (IsPairAdmissiblePolynomial.of_ratio
    (IsPairAdmissibleRatio.of_contDiffOn hV (div_pos hd hD)
      (contDiffOn_const.mul (pairPhaseResidue_contDiffOn D d hV')).exp)).smul hf

lemma HasGlobalShift.congr {V : Set 𝓐} {D d lam : ℝ} (hD : 0<D) (hd : 0<d) (hV : IsOpen V)
    {f g : 𝓐×ℝ→ℝ→ℂ} (hf : HasGlobalShift V D d lam f)
    (he : ∀ a∈V,∀ t∈Ioo 0 (d/D),∀ τ,g (a,t) τ=f (a,t) τ) :
    HasGlobalShift V D d lam g := by
  obtain ⟨F,hF,hFe⟩ := hf
  refine ⟨F,hF,fun a ha G hG=>hFe a ha G ?_⟩
  unfold MatchesRight at hG ⊢
  have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a,0),p.1∈V ∧ p.2<1 :=
    nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
  filter_upwards [hG,hn,self_mem_nhdsWithin] with p hp hpV hp0 τ
  have ht : d/D*(1-p.2)∈Ioo 0 (d/D) :=
    ⟨mul_pos (div_pos hd hD) (sub_pos.2 hpV.2),by nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from hp0)]⟩
  rw [←he p.1 hpV.1 _ ht]
  exact hp τ

/-- Construct coherent charts from the bounded class with
one finite free-log degree. -/
theorem exists_coherentEndpointCharts {V : Set 𝓐} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (hV : IsOpen V) {f : 𝓐×ℝ→ℝ→ℂ} (hf : IsPairBoundedAdmissiblePolynomial V (d/D) f 0) :
    ∃ K M : ℕ,∃ G : ∀ a : 𝓐,PairEndpointExpression 𝓐 a,
      (∀ a∈V,∀ j,(G a).tauPower j≤K ∧ (G a).logPower j≤M) ∧
      (∀ a∈V,(G a).MatchesRight D d 0 f) ∧
      ∀ lam a,a∈V → ∀ᶠ b in 𝓝 a,b∈V → ∃ R>0,∀ u,0<u → u<R → ∀ τ,
        (G b).shifted lam (b,u) τ=(G a).shifted lam (b,u) τ := by
  classical
  obtain ⟨K,M,h⟩ := hf.exists_rightShiftCharts hV (div_pos hd hD)
  let J (a : 𝓐) : Fin (K+1)→JointLaurentSection 𝓐 ℂ a :=
    if ha : a∈V then Classical.choose (h a ha) else fun j=>
      (monomial (a₀:=a) 0 0 0).toJointLaurentSection
  let G := fun a=>ofChart (J a)
  have hJ a ha := (Classical.choose_spec (h a ha)).2
  have hj (a : 𝓐) (ha : a∈V) : IsPairRightShiftChart f (d/D) a (J a) := by simpa [J,ha] using hJ a ha
  refine ⟨K,M,G,?_,fun a ha=>MatchesRight.chart_at_zero (hj a ha),?_⟩
  · intro a ha j
    have hJM : ∀ k l,(J a k).logPower l≤M := by
      unfold J
      rw [dif_pos ha]
      exact (Classical.choose_spec (h a ha)).1
    unfold G ofChart ofIndex JointLaurentSection.ofIndex
    exact ⟨Nat.le_of_lt_succ ((Fintype.equivFin (Σ j,Fin (J a j).size)).symm j).1.isLt,
      hJM _ _⟩
  · intro lam a ha
    filter_upwards [IsPairRightShiftChart.coherent J hj ha] with b hb hbV
    obtain ⟨R,hR,he⟩ := hb hbV
    exact ⟨R,hR,fun u hu huR τ=>by simp only [G,shifted_ofChart];exact he u hu huR τ lam⟩

lemma globalShift_uniqueOn {V : Set 𝓐} {D d lam : ℝ} (hD : 0<D) (hd : 0<d)
    {f g : 𝓐×ℝ→ℝ→ℂ} (hf : IsPairAdmissiblePolynomial V (d/D) f 0)
    (hg : IsPairAdmissiblePolynomial V (d/D) g 0)
    (he : ∀ a∈V,∃ H : PairEndpointExpression 𝓐 a,H.MatchesRight D d lam f ∧ H.MatchesRight D d lam g) :
    ∀ a∈V,∀ t∈Ioo 0 (d/D),∀ τ,f (a,t) τ=g (a,t) τ := by
  intro a ha t ht τ
  obtain ⟨H,hF,hG⟩ := he a ha
  have hnear := ((hF.fixed).and (hG.fixed)).mono fun u hu=>fun τ=>(hu.1 τ).trans (hu.2 τ).symm
  obtain ⟨R,hR,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  let T := d/D
  have hT : 0<T := div_pos hd hD
  let u := min R 1/2
  let p := T*(1-u)
  have hmin : 0 < min R (1:ℝ) := lt_min hR zero_lt_one
  have hu : u∈Ioo 0 (min R 1) := ⟨by dsimp [u];linarith,by dsimp [u];linarith⟩
  have hp : p∈Ioo 0 T := ⟨mul_pos hT (sub_pos.2 (hu.2.trans_le (min_le_right _ _))),by
    dsimp [p];nlinarith [mul_pos hT hu.1]⟩
  have hvan : (fun t=>f (a,t) τ)=ᶠ[𝓝 p] fun t=>g (a,t) τ := by
    have hv : (fun t=>1-t/T) p ∈ Ioo 0 R := by
      change 1-p/T ∈ Ioo 0 R
      rw [show 1-p/T=u by dsimp [p];field_simp [hT.ne'];ring]
      exact ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩
    have hc : Continuous (fun t : ℝ=>1-t/T) := continuous_const.sub (continuous_id.div_const _)
    have hn := hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hv)
    filter_upwards [hn] with t h₁
    have h' := h h₁ τ
    rw [show d/D*(1-(1-t/T))=t by change T*(1-(1-t/T))=t;field_simp [hT.ne'];ring] at h'
    exact h'
  exact (show AnalyticOnNhd ℝ (fun t=>f (a,t) τ) (Ioo 0 T) from
    fun t ht=>hf.analyticAt_radial ha ht τ).eqOn_of_preconnected_of_eventuallyEq
      (fun t ht=>hg.analyticAt_radial ha ht τ) isPreconnected_Ioo hp hvan ht

end MolecularGround
