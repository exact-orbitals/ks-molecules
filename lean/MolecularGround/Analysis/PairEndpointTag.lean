module
public import MolecularGround.Analysis.PairEndpointTagCoefficients
open Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m k q : ℕ}
local notation "𝓐" => Config m×Config 1

theorem exists_tagExpr {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) (ha : a₀∈pairNonparallel m)
    {C : Set (Config k)} (hC : IsDirectionCone C) (hk : 1≤k)
    (Q : 𝓐→L[ℝ] Config k) (hQ : Q a₀∈C)
    {γ : Config k→ℝ} (hγ : ContDiffOn ℝ ∞ γ C) (j : ℤ) (h : ℕ) (hh : 2≤h)
    (y : Config q) (v : Fin k×Fin 3→𝓐)
    (L : PairEndpointExpression 𝓐 a₀) (lfun : ℝ→ℝ→ℝ)
    (hl : ∀ lam (p : 𝓐×ℝ) τ, L.shifted lam p τ=(lfun (d/D*(1-p.2)) τ:ℂ)) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {f : 𝓐×ℝ→ℝ→ℂ},
      G.MatchesRight D d lam f →
      H.MatchesRight D d lam (fun p τ=>tagForm mol h (pos y) γ j (lfun p.2 τ) (Q p.1)
        (f p τ) (fun e=>pairDirectional D d f (v e) p τ)
        (fun e=>pairDirectional D d (pairDirectional D d f (v e)) (v e) p τ)) := by
  obtain ⟨A,B,hAB⟩ := exists_affineCoefficients (hC.isOpenCone hk) Q hQ hγ j L
  have hM : ContDiffAt ℝ ∞ (fun a=>mol.tagMultipole (h-1) (Q a) (pos y)) a₀ :=
    ((contDiffOn_tagMultipole_pos mol hC (show h-1≠0 by omega) y).contDiffAt
      (hC.isOpen.mem_nhds hQ)).comp a₀ Q.contDiff.contDiffAt
  let M0 := angularFactor _ hM
  refine ⟨(M0.mul G).sub ((differentialCorrection G D d ha v A B).constMul
      (if h=2 then 1 else 0)),?_⟩
  intro lam f hf
  have hAB' := hAB D d lam lfun (hl lam)
  have hA := fun e=>(hAB' e).mono fun p hp τ=>(hp τ).1
  have hB := fun e=>(hAB' e).mono fun p hp τ=>(hp τ).2
  have hM0 : ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0), ∀ τ,
      M0.shifted lam p τ=(mol.tagMultipole (h-1) (Q p.1) (pos y):ℂ) :=
    Filter.Eventually.of_forall fun p τ=>by simp [M0,shifted,eval_angularFactor]
  exact hf.tagForm hD hd ha v A B (aa:=fun e p τ=>partialDeriv e (seriesLogAmplitude γ j (lfun p.2 τ)) (Q p.1))
    (bb:=fun e p τ=>partialDeriv e (partialDeriv e (seriesLogAmplitude γ j (lfun p.2 τ))) (Q p.1))
    (mm:=fun a=>mol.tagMultipole (h-1) (Q a) (pos y)) (M0:=M0) hA hB hM0 h

theorem exists_innerTagExpr {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {γ : Config 1→ℝ} (hγ : ContDiffOn ℝ ∞ γ {0}ᶜ) (j : ℤ) (h : ℕ) (hh : 2≤h) (y : Config q) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {f : 𝓐×ℝ→ℝ→ℂ},
      G.MatchesRight D d lam f → IsPairAdmissiblePolynomial V (d/D) f 0 →
      H.MatchesRight D d lam (pairInnerTag mol D d h (pos y) γ j f) := by
  obtain ⟨H,hH⟩ := G.exists_tagExpr mol hD hd (hV' ha) isDirectionCone_single (by omega)
    (ContinuousLinearMap.snd ℝ _ _) (hV' ha).2.1 hγ j h hh y
    (fun e=>(0,EuclideanSpace.single e 1)) (innerLog (d/D) (div_pos hd hD))
    (fun t τ=>pairCharacteristicInnerLog D d τ t) (fun lam p τ=>shifted_innerLog hD hd p τ lam)
  refine ⟨H,?_⟩
  intro lam f hf hf'
  have h := hH lam hf
  have hnear : ∀ᶠ p : 𝓐×ℝ in 𝓝 (a₀,0), p.1∈V ∧ p.2<1 :=
    ((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩
  unfold MatchesRight at h ⊢
  filter_upwards [h,hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p hp hVt h0 τ
  rw [pairInnerTag_eq_tagForm (mol:=mol) hD hd hV hV' hf' _ _ γ j hVt.1]
  · exact hp τ
  · exact ⟨mul_pos (div_pos hd hD) (sub_pos.2 hVt.2),
      by nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from h0)]⟩

theorem exists_outerTagExpr {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    {γ : Config m→ℝ} (hγ : ContDiffOn ℝ ∞ γ C) (j : ℤ) (h : ℕ) (hh : 2≤h) (y : Config q) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {f : 𝓐×ℝ→ℝ→ℂ},
      G.MatchesRight D d lam f → IsPairAdmissiblePolynomial V (d/D) f 0 →
      H.MatchesRight D d lam (pairOuterTag mol D d h (pos y) γ j f) := by
  obtain ⟨H,hH⟩ := G.exists_tagExpr mol hD hd (hV' ha) hC (one_le_of_mem_pairNonparallel (hV' ha))
    (ContinuousLinearMap.fst ℝ _ _) (hVC _ ha) hγ j h hh y
    (fun e=>(EuclideanSpace.single e 1,0)) outerLog
    (fun t τ=>pairCharacteristicOuterLog D d τ t) (fun lam p τ=>shifted_outerLog hD hd p τ lam)
  refine ⟨H,?_⟩
  intro lam f hf hf'
  have h := hH lam hf
  have hnear : ∀ᶠ p : 𝓐×ℝ in 𝓝 (a₀,0), p.1∈V ∧ p.2<1 :=
    ((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩
  unfold MatchesRight at h ⊢
  filter_upwards [h,hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p hp hVt h0 τ
  rw [pairOuterTag_eq_tagForm (mol:=mol) hD hd hV hV' hf' _ _ γ j hVt.1]
  · exact hp τ
  · exact ⟨mul_pos (div_pos hd hD) (sub_pos.2 hVt.2),
      by nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from h0)]⟩

end MolecularGround.PairEndpointExpression
