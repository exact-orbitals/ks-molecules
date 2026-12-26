module
public import MolecularGround.Analysis.PairEndpointJointMatch
open MeasureTheory Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m k : ℕ}
local notation "𝓐" => Config m×Config 1

/-- The integrated affine multipole correction admits one joint
endpoint expression: finite split in the spectator removes all
pointwise-in-y radius issues. -/
theorem exists_jointMultipoleCorrection {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    (mol : Molecule) {D d : ℝ} {V : Set 𝓐} (hV : IsOpen V) (ha : a₀∈V)
    {C : Set (Config k)} (hC : IsDirectionCone C) (Q : 𝓐→L[ℝ] Config k)
    (hVC : ∀ a∈V,Q a∈C) {h : ℕ} (hh : h≠0)
    {φ w : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s) (hw : HasWeight s w) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {f : 𝓐×ℝ→ℝ→ℂ},
      G.MatchesRight D d lam f →
      H.MatchesRight D d lam (fun p τ=>f p τ*
        ((∫ y,inner ℂ (φ y) ((mol.tagMultipole h (Q p.1) (pos (oneConfig y)):ℂ)*w y))-
         (mol.tagMultipole h (Q p.1) (pos (0:Config 1)):ℂ)*(∫ y,inner ℂ (φ y) (w y)))) := by
  obtain ⟨ι,_,u,g,hu,hg,he⟩ := IsSplit.tagMultipole (q:=1) mol hC hh
  let z := ∫ y,inner ℂ (φ y) (w y)
  let c := fun j=>(∫ y,inner ℂ (φ y) (g j (oneConfig y)*w y))-g j 0*z
  have hsm (j : ι) : ContDiffAt ℝ ∞ (fun a=>u j (Q a)) a₀ :=
    ((hu j).1.contDiffAt (hC.isOpen.mem_nhds (hVC _ ha))).comp a₀ Q.contDiff.contDiffAt
  refine ⟨sum fun j=>((angularFactor _ (hsm j)).mul G).constMul (c j),?_⟩
  intro lam f hf
  have hsum := MatchesRight.sum fun j=>(hf.angularMul (fun a=>u j (Q a)) (hsm j)).constMul (c j)
  unfold MatchesRight at hsum ⊢
  have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a₀,0), p.1∈V :=
    (continuous_fst.continuousAt.eventually (hV.mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsum,hn] with p hp hpV τ
  have h1 : (∫ y,inner ℂ (φ y) ((mol.tagMultipole h (Q p.1) (pos (oneConfig y)):ℂ)*w y))=
      ∑ j,(∫ y,inner ℂ (φ y) (g j (oneConfig y)*w y))*(u j (Q p.1):ℂ) := by
    rw [←integral_const_mul_sum hφ hs hw hg (fun j=>(u j (Q p.1):ℂ))]
    apply integral_congr_ae
    filter_upwards with y
    congr 3
    have he' : (mol.tagMultipole h (Q p.1) (pos (oneConfig y)):ℂ)=_ := he _ (hVC _ hpV) (oneConfig y)
    rw [he']
    exact Finset.sum_congr rfl fun j _=>by simp [Complex.real_smul,mul_comm]
  have he0 : (mol.tagMultipole h (Q p.1) (pos (0:Config 1)):ℂ)=_ := he _ (hVC _ hpV) 0
  rw [h1,he0,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.mul_sum]
  convert hp τ using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.real_smul,c,z]
  ring

theorem exists_jointProjectedInnerExpr {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {γ : Config 1→ℝ} (hγ : ContDiffOn ℝ ∞ γ {0}ᶜ) (j : ℤ) (h : ℕ) (hh : 2 ≤ h)
    {φ w : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s) (hw : HasWeight s w) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {f : 𝓐×ℝ→ℝ→ℂ},
      G.MatchesRight D d lam f → IsPairAdmissiblePolynomial V (d/D) f 0 →
      H.MatchesRight D d lam (fun p τ=>∫ y,inner ℂ (φ y)
        (pairInnerTag mol D d h (fun _ : Fin 1=>y) γ j f p τ*w y)) := by
  obtain ⟨H,hH⟩ := G.exists_innerTagExpr mol hD hd hV hV' ha hγ j h hh (0:Config 1)
  obtain ⟨M,hM⟩ := G.exists_jointMultipoleCorrection mol (D:=D) (d:=d) hV ha isDirectionCone_single
    (ContinuousLinearMap.snd ℝ _ _) (fun a ha=>(hV' ha).2.1) (h:=h-1) (by omega) hφ hs hw
  let z := ∫ y,inner ℂ (φ y) (w y)
  refine ⟨(H.constMul z).add M,?_⟩
  intro lam f hf hf'
  have hmatch := ((hH lam hf hf').constMul z).add (hM lam hf)
  unfold MatchesRight at hmatch ⊢
  have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a₀,0), p.1∈V ∧ p.2<1 :=
    nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
  filter_upwards [hmatch,hn,self_mem_nhdsWithin] with p hp hpV hp0 τ
  let t := d/D*(1-p.2)
  have ht : t∈Ioo 0 (d/D) := ⟨mul_pos (div_pos hd hD) (sub_pos.2 hpV.2),
    by dsimp [t];nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from hp0)]⟩
  let U := fun y : Config 1=>pairInnerTag mol D d h (pos y) γ j f (p.1,t) τ
  let M₀ := fun y : Config 1=>(mol.tagMultipole (h-1) p.1.2 (pos y):ℂ)
  have hM₀ := tagMultipole_growth (q:=1) mol isDirectionCone_single (hV' hpV.1).2.1 (h:=h-1) (by omega)
  have he (y : Config 1) : U y=U 0+(M₀ y-M₀ 0)*f (p.1,t) τ := by
    simp only [U,M₀,pairInnerTag_eq_tagForm hD hd hV hV' hf' h _ γ j hpV.1 ht]
    exact tagForm_affine_y mol h γ j _ _ _ _ _ y
  have hp' := (integral_inner_affine hφ hs hw hM₀ he).2
  have hp'' : (∫ y,inner ℂ (φ y) (pairInnerTag mol D d h (fun _ : Fin 1=>y) γ j f (p.1,t) τ*w y)) =
      z*U 0+f (p.1,t) τ*((∫ y,inner ℂ (φ y) (M₀ (oneConfig y)*w y))-M₀ 0*z) := by
    calc
      _ = ∫ y,inner ℂ (φ y) (U (oneConfig y)*w y) := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [U,pos_oneConfig_eq]
      _ = _ := by rw [hp'];dsimp [z];ring
  rw [show d/D*(1-p.2)=t from rfl,hp'']
  exact hp τ

theorem exists_jointProjectedOuterExpr {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    {γ : Config m→ℝ} (hγ : ContDiffOn ℝ ∞ γ C) (j : ℤ) (h : ℕ) (hh : 2 ≤ h)
    {φ w : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s) (hw : HasWeight s w) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {f : 𝓐×ℝ→ℝ→ℂ},
      G.MatchesRight D d lam f → IsPairAdmissiblePolynomial V (d/D) f 0 →
      H.MatchesRight D d lam (fun p τ=>∫ y,inner ℂ (φ y)
        (pairOuterTag mol D d h (fun _ : Fin 1=>y) γ j f p τ*w y)) := by
  obtain ⟨H,hH⟩ := G.exists_outerTagExpr mol hD hd hV hV' ha hC hVC hγ j h hh (0:Config 1)
  obtain ⟨M,hM⟩ := G.exists_jointMultipoleCorrection mol (D:=D) (d:=d) hV ha hC
    (ContinuousLinearMap.fst ℝ _ _) hVC (h:=h-1) (by omega) hφ hs hw
  let z := ∫ y,inner ℂ (φ y) (w y)
  refine ⟨(H.constMul z).add M,?_⟩
  intro lam f hf hf'
  have hmatch := ((hH lam hf hf').constMul z).add (hM lam hf)
  unfold MatchesRight at hmatch ⊢
  have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a₀,0), p.1∈V ∧ p.2<1 :=
    nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
  filter_upwards [hmatch,hn,self_mem_nhdsWithin] with p hp hpV hp0 τ
  let t := d/D*(1-p.2)
  have ht : t∈Ioo 0 (d/D) := ⟨mul_pos (div_pos hd hD) (sub_pos.2 hpV.2),
    by dsimp [t];nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from hp0)]⟩
  let U := fun y : Config 1=>pairOuterTag mol D d h (pos y) γ j f (p.1,t) τ
  let M₀ := fun y : Config 1=>(mol.tagMultipole (h-1) p.1.1 (pos y):ℂ)
  have hM₀ := tagMultipole_growth (q:=1) mol hC (hVC _ hpV.1) (h:=h-1) (by omega)
  have he (y : Config 1) : U y=U 0+(M₀ y-M₀ 0)*f (p.1,t) τ := by
    simp only [U,M₀,pairOuterTag_eq_tagForm hD hd hV hV' hf' h _ γ j hpV.1 ht]
    exact tagForm_affine_y mol h γ j _ _ _ _ _ y
  have hp' := (integral_inner_affine hφ hs hw hM₀ he).2
  have hp'' : (∫ y,inner ℂ (φ y) (pairOuterTag mol D d h (fun _ : Fin 1=>y) γ j f (p.1,t) τ*w y)) =
      z*U 0+f (p.1,t) τ*((∫ y,inner ℂ (φ y) (M₀ (oneConfig y)*w y))-M₀ 0*z) := by
    calc
      _ = ∫ y,inner ℂ (φ y) (U (oneConfig y)*w y) := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [U,pos_oneConfig_eq]
      _ = _ := by rw [hp'];dsimp [z];ring
  rw [show d/D*(1-p.2)=t from rfl,hp'']
  exact hp τ

end MolecularGround.PairEndpointExpression
