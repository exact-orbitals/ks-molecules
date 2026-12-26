module
public import MolecularGround.Analysis.PairEndpointResidual
open MeasureTheory Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

theorem scalarWeakResidual_admissible {K : ℕ→ℕ} (mol : Molecule) {D d : ℝ}
    (hD : 0<D) (hd : 0<d) {V : Set 𝓐} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    (w : ∀ k,Fin (K k)→R3→ℂ) (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (d/D) (F k j) 0)
    (e : ℝ) (r i : ℕ) (η : R3→ℝ) (hη : IsTest η) :
    IsPairAdmissiblePolynomial V (d/D) (fun p τ=>scalarWeakResidual mol D d e r i w F η p.1 p.2 τ) 0 := by
  let g : R3→ℝ := fun y=>mol.oneElectron η y-e*η y
  let φ : R3→ℂ := fun y=>(η y:ℂ)
  have hφ : MemLp φ 2 volume := Complex.ofRealCLM.comp_memLp' hη.memLp
  have h1 := IsPairAdmissiblePolynomial.sum (fun j=>(hF (i+1) j).const_mul (∫ y,g y • w (i+1) j y))
  have h2 : IsPairAdmissiblePolynomial V (d/D) (fun p τ=>∑ j,
    (∫ y,η y • w i j y)*pairTransport D d r i (F i j) p τ) 0 :=
    .sum fun j=>((hF i j).reducedTransport hD hd r i hV hV').const_mul _ |>.congr
      fun a ha t ht τ=>by rw [pairTransport_eq_reduced hD hd _ _ _ _ ht.2]
  have h3 := (integral_inner_pairSource (mol:=mol) (w:=w) (F:=F) (i:=i) hC hD hd hV hV' hVC hs
    (fun k _ j=>hw k j) (fun k _ j=>hF k j) r hφ).1
  simpa only [g,φ,PairConeInitial.real_inner_eq_smul,scalarWeakResidual] using (h1.add h2).add h3

theorem shifted_residual_zero {a₀ : Config m × Config 1} {K : ℕ→ℕ}
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    (w : ∀ k,Fin (K k)→R3→ℂ) (G : ∀ k,Fin (K k)→PairEndpointExpression 𝓐 a₀)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    (F F' : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (d/D) (F k j) 0)
    (hF' : ∀ k j,IsPairAdmissiblePolynomial V (d/D) (F' k j) 0)
    (lam : ℝ) (hG : ∀ k j,(G k j).MatchesRight D d 0 (F k j))
    (hG' : ∀ k j,(G k j).MatchesRight D d lam (F' k j))
    (e : ℝ) (r i : ℕ) (η : R3→ℝ) (hη : IsTest η)
    (hz : ∀ t∈Ioo 0 (d/D),∀ τ,scalarWeakResidual mol D d e r i w F η a₀ t τ=0) :
    ∀ t∈Ioo 0 (d/D),∀ τ,scalarWeakResidual mol D d e r i w F' η a₀ t τ=0 := by
  obtain ⟨H,hH⟩ := exists_residualExpr w G mol hD hd hV hV' ha hC hVC e r i η hη hs hw
  have h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ),∀ τ,scalarWeakResidual mol D d e r i w F η a₀ (d/D*(1-u)) τ=0 := by
    filter_upwards [Ioo_mem_nhdsGT (show 0<(1:ℝ) by norm_num)] with u hu τ
    exact hz _ ⟨mul_pos (div_pos hd hD) (sub_pos.2 hu.2),by nlinarith [mul_pos (div_pos hd hD) hu.1]⟩ τ
  have hnear := (hH 0 hG hF).shift_zero (hH lam hG' hF') h₀
  obtain ⟨S,hS,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  let T := d/D
  let u := min S 1/2
  let p := T*(1-u)
  have hmin : 0 < min S (1:ℝ) := lt_min hS zero_lt_one
  have hu : u∈Ioo 0 (min S 1) := ⟨by dsimp [u];linarith,by dsimp [u];linarith⟩
  have hT : 0<T := div_pos hd hD
  have hp : p∈Ioo 0 T := by
    dsimp [p]
    exact ⟨mul_pos hT (sub_pos.2 (hu.2.trans_le (min_le_right _ _))),by nlinarith [mul_pos hT hu.1]⟩
  intro t ht τ
  have hAdm := scalarWeakResidual_admissible mol hD hd hV hV' hC hVC w F' hs hw hF' e r i η hη
  have hvan : (fun t=>scalarWeakResidual mol D d e r i w F' η a₀ t τ)=ᶠ[𝓝 p] fun _=>0 := by
    have hv : (fun t=>1-t/T) p ∈ Ioo 0 S := by
      change 1-p/T ∈ Ioo 0 S

      rw [show 1-p/T=u by dsimp [p];field_simp [hT.ne'];ring]
      exact ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩
    have hc : Continuous (fun t : ℝ=>1-t/T) := continuous_const.sub (continuous_id.div_const _)
    have hn := hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hv)
    filter_upwards [hn] with t h
    have h' := he h τ
    rw [show d/D*(1-(1-t/T))=t by change T*(1-(1-t/T))=t;field_simp [hT.ne'];ring] at h'
    exact h'
  exact (show AnalyticOnNhd ℝ (fun t=>scalarWeakResidual mol D d e r i w F' η a₀ t τ) (Ioo 0 T) from
    fun t ht=>by exact hAdm.analyticAt_radial ha ht τ).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _=>analyticAt_const) isPreconnected_Ioo hp hvan ht

end MolecularGround.PairEndpointExpression
