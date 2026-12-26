module
public import MolecularGround.Analysis.PairEndpointFixedMatch
public import MolecularGround.Analysis.PairWeakUnshifted
open MeasureTheory Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m k : ℕ}
local notation "𝓐" => Config m×Config 1

lemma tagForm_affine_y (mol : Molecule) (h : ℕ) (γ : Config k→ℝ) (j : ℤ) (l : ℝ)
    (X : Config k) (z : ℂ) (z₁ z₂ : Fin k×Fin 3→ℂ) (y : Config 1) :
    tagForm mol h (pos y) γ j l X z z₁ z₂ =
      tagForm mol h (pos (0:Config 1)) γ j l X z z₁ z₂ +
        ((mol.tagMultipole (h-1) X (pos y):ℂ)-(mol.tagMultipole (h-1) X (pos (0:Config 1)):ℂ))*z := by
  simp only [tagForm,Complex.real_smul]
  ring

theorem exists_projectedInnerExpr {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {γ : Config 1→ℝ} (hγ : ContDiffOn ℝ ∞ γ {0}ᶜ) (j : ℤ) (h : ℕ) (hh : 2 ≤ h)
    {φ w : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s) (hw : HasWeight s w) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {f : 𝓐×ℝ→ℝ→ℂ},
      G.MatchesRight D d lam f → IsPairAdmissiblePolynomial V (d/D) f 0 →
      H.MatchesFixed D d lam (fun t τ=>∫ y,inner ℂ (φ y)
        (pairInnerTag mol D d h (fun _ : Fin 1=>y) γ j f (a₀,t) τ*w y)) := by
  obtain ⟨H,hH⟩ := G.exists_innerTagExpr mol hD hd hV hV' ha hγ j h hh (0:Config 1)
  let M := fun y : Config 1=>(mol.tagMultipole (h-1) a₀.2 (pos y):ℂ)
  let z := ∫ y,inner ℂ (φ y) (w y)
  let q := (∫ y,inner ℂ (φ y) (M (oneConfig y)*w y))-M 0*z
  refine ⟨(H.constMul z).add (G.constMul q),?_⟩
  intro lam f hf hf'
  have hmatch := ((hH lam hf hf').fixed.constMul z).add (hf.fixed.constMul q)
  unfold MatchesFixed at hmatch ⊢
  filter_upwards [hmatch,Ioo_mem_nhdsGT (show 0<(1:ℝ) by norm_num)] with u hu hu' τ
  let t := d/D*(1-u)
  have ht : t∈Ioo 0 (d/D) := ⟨mul_pos (div_pos hd hD) (sub_pos.2 hu'.2),
    by dsimp [t];nlinarith [mul_pos (div_pos hd hD) hu'.1]⟩
  let U := fun y : Config 1=>pairInnerTag mol D d h (pos y) γ j f (a₀,t) τ
  have hM := tagMultipole_growth (q:=1) mol isDirectionCone_single (hV' ha).2.1 (h:=h-1) (by omega)
  have he (y : Config 1) : U y=U 0+(M y-M 0)*f (a₀,t) τ := by
    simp only [U,M,pairInnerTag_eq_tagForm hD hd hV hV' hf' h _ γ j ha ht]
    exact tagForm_affine_y mol h γ j _ _ _ _ _ y
  have hp := (integral_inner_affine hφ hs hw hM he).2
  have hp' : (∫ y,inner ℂ (φ y) (pairInnerTag mol D d h (fun _ : Fin 1=>y) γ j f (a₀,t) τ*w y)) =
      z * U 0 + q * f (a₀,t) τ := by
    calc
      _ = ∫ y,inner ℂ (φ y) (U (oneConfig y)*w y) := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [U,pos_oneConfig_eq]
      _ = _ := by rw [hp];dsimp [z,q];ring
  rw [show d/D*(1-u)=t from rfl,hp']
  exact hu τ

theorem exists_projectedOuterExpr {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    {γ : Config m→ℝ} (hγ : ContDiffOn ℝ ∞ γ C) (j : ℤ) (h : ℕ) (hh : 2 ≤ h)
    {φ w : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s) (hw : HasWeight s w) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {f : 𝓐×ℝ→ℝ→ℂ},
      G.MatchesRight D d lam f → IsPairAdmissiblePolynomial V (d/D) f 0 →
      H.MatchesFixed D d lam (fun t τ=>∫ y,inner ℂ (φ y)
        (pairOuterTag mol D d h (fun _ : Fin 1=>y) γ j f (a₀,t) τ*w y)) := by
  obtain ⟨H,hH⟩ := G.exists_outerTagExpr mol hD hd hV hV' ha hC hVC hγ j h hh (0:Config 1)
  let M := fun y : Config 1=>(mol.tagMultipole (h-1) a₀.1 (pos y):ℂ)
  let z := ∫ y,inner ℂ (φ y) (w y)
  let q := (∫ y,inner ℂ (φ y) (M (oneConfig y)*w y))-M 0*z
  refine ⟨(H.constMul z).add (G.constMul q),?_⟩
  intro lam f hf hf'
  have hmatch := ((hH lam hf hf').fixed.constMul z).add (hf.fixed.constMul q)
  unfold MatchesFixed at hmatch ⊢
  filter_upwards [hmatch,Ioo_mem_nhdsGT (show 0<(1:ℝ) by norm_num)] with u hu hu' τ
  let t := d/D*(1-u)
  have ht : t∈Ioo 0 (d/D) := ⟨mul_pos (div_pos hd hD) (sub_pos.2 hu'.2),
    by dsimp [t];nlinarith [mul_pos (div_pos hd hD) hu'.1]⟩
  let U := fun y : Config 1=>pairOuterTag mol D d h (pos y) γ j f (a₀,t) τ
  have hM := tagMultipole_growth (q:=1) mol hC (hVC _ ha) (h:=h-1) (by omega)
  have he (y : Config 1) : U y=U 0+(M y-M 0)*f (a₀,t) τ := by
    simp only [U,M,pairOuterTag_eq_tagForm hD hd hV hV' hf' h _ γ j ha ht]
    exact tagForm_affine_y mol h γ j _ _ _ _ _ y
  have hp := (integral_inner_affine hφ hs hw hM he).2
  have hp' : (∫ y,inner ℂ (φ y) (pairOuterTag mol D d h (fun _ : Fin 1=>y) γ j f (a₀,t) τ*w y)) =
      z * U 0 + q * f (a₀,t) τ := by
    calc
      _ = ∫ y,inner ℂ (φ y) (U (oneConfig y)*w y) := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [U,pos_oneConfig_eq]
      _ = _ := by rw [hp];dsimp [z,q];ring
  rw [show d/D*(1-u)=t from rfl,hp']
  exact hu τ

end MolecularGround.PairEndpointExpression
