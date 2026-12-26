module
public import MolecularGround.Analysis.PairEndpointProjectedTag
open MeasureTheory Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

theorem exists_sourceExpr {a₀ : Config m × Config 1} {K : ℕ→ℕ}
    (w : ∀ k,Fin (K k)→R3→ℂ)
    (G : ∀ k,Fin (K k)→PairEndpointExpression 𝓐 a₀)
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    (r i : ℕ) {φ : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s)
    (hw : ∀ k j,HasWeight s (w k j)) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ},
      (∀ k j,(G k j).MatchesRight D d lam (F k j)) →
      (∀ k j,IsPairAdmissiblePolynomial V (d/D) (F k j) 0) →
      H.MatchesFixed D d lam (fun t τ=>∫ y,inner ℂ (φ y)
        (pairSource mol D d r w F i (a₀,t) τ y)) := by
  have hγ₁ := (isConeExponent_tagExponent mol 1 d isDirectionCone_single le_rfl).smooth
  have hγ₂ := (isConeExponent_tagExponent mol 2 D hC (one_le_of_mem_pairNonparallel (hV' ha))).smooth
  choose I hI using fun (k : Fin i) (j : Fin (K k))=>
    (G k j).exists_projectedInnerExpr mol hD hd hV hV' ha hγ₁ (-(k:ℤ)) (i+1-k)
      (show 2 ≤ i+1-(k:ℕ) by omega) hφ hs (hw k j)
  choose O hO using fun (k : Fin i) (j : Fin (K (i-1-k)))=>
    (G (i-1-k) j).exists_projectedOuterExpr mol hD hd hV hV' ha hC hVC hγ₂ (-(r:ℤ)) ((k:ℕ)+2)
      (show 2 ≤ (k:ℕ)+2 by omega) hφ hs (hw _ j)
  refine ⟨(sum fun k=>sum (I k)).add (sum fun k : Fin i=>sum fun j=>
    (ratioPow (d/D) ((k:ℕ)+2)).mul (O k j)),?_⟩
  intro lam F hGF hF
  have hi (k : Fin i) := MatchesFixed.sum (fun j=>hI k j lam (hGF k j) (hF k j))
  have ho (k : Fin i) := MatchesFixed.sum (fun j=>(hO k j lam (hGF _ j) (hF _ j)).ratioPow ((k:ℕ)+2))
  have hh := (MatchesFixed.sum hi).add (MatchesFixed.sum ho)
  unfold MatchesFixed at hh ⊢
  filter_upwards [hh,Ioo_mem_nhdsGT (show 0<(1:ℝ) by norm_num)] with u hu hu' τ
  let t := d/D*(1-u)
  have ht : t∈Ioo 0 (d/D) := ⟨mul_pos (div_pos hd hD) (sub_pos.2 hu'.2),
    by dsimp [t];nlinarith [mul_pos (div_pos hd hD) hu'.1]⟩
  rw [(integral_inner_pairSource (mol:=mol) (i:=i) (w:=w) (F:=F) hC hD hd hV hV' hVC hs
    (fun k _ j=>hw k j) (fun k _ j=>hF k j) r hφ).2 a₀ ha t ht τ]
  simpa only [Finset.sum_range,Finset.smul_sum] using hu τ

def scalarWeakResidual {K : ℕ→ℕ} (mol : Molecule) (D d e : ℝ) (r i : ℕ)
    (w : ∀ k,Fin (K k)→R3→ℂ) (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (η : R3→ℝ) (a : 𝓐) (t τ : ℝ) : ℂ :=
    (∑ j,(∫ y,(mol.oneElectron η y-e*η y) • w (i+1) j y)*F (i+1) j (a,t) τ) +
    (∑ j,(∫ y,η y • w i j y)*pairTransport D d r i (F i j) (a,t) τ) +
    (∫ y,η y • pairSource mol D d r w F i (a,t) τ y)

theorem exists_residualExpr {a₀ : Config m × Config 1} {K : ℕ→ℕ}
    (w : ∀ k,Fin (K k)→R3→ℂ) (G : ∀ k,Fin (K k)→PairEndpointExpression 𝓐 a₀)
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    (e : ℝ) (r i : ℕ) (η : R3→ℝ) (hη : IsTest η) {s : ℝ} (hs : 0<s)
    (hw : ∀ k j,HasWeight s (w k j)) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ},
      (∀ k j,(G k j).MatchesRight D d lam (F k j)) →
      (∀ k j,IsPairAdmissiblePolynomial V (d/D) (F k j) 0) →
      H.MatchesFixed D d lam (scalarWeakResidual mol D d e r i w F η a₀) := by
  have hφ : MemLp (fun y=>(η y:ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hη.memLp
  obtain ⟨S,hS⟩ := exists_sourceExpr w G mol hD hd hV hV' ha hC hVC r i hφ hs hw
  let H₁ := sum fun j=>(G (i+1) j).constMul (∫ y,(mol.oneElectron η y-e*η y) • w (i+1) j y)
  let H₂ := sum fun j=>((G i j).transportExpr D d r i (hV' ha)).constMul (∫ y,η y • w i j y)
  refine ⟨(H₁.add H₂).add S,?_⟩
  intro lam F hGF hF
  have h1 := MatchesFixed.sum fun j=>((hGF (i+1) j).fixed).constMul (∫ y,(mol.oneElectron η y-e*η y) • w (i+1) j y)
  have h2 := MatchesFixed.sum fun j=>(((hGF i j).transport hD hd (hV' ha) r i).fixed).constMul (∫ y,η y • w i j y)
  have h3 := hS lam hGF hF
  change ((H₁.add H₂).add S).MatchesFixed D d lam (fun t τ=>scalarWeakResidual mol D d e r i w F η a₀ t τ)

  simpa only [H₁,H₂,scalarWeakResidual,PairConeInitial.real_inner_eq_smul] using (h1.add h2).add h3

end MolecularGround.PairEndpointExpression
