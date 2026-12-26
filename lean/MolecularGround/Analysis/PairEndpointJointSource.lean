module
public import MolecularGround.Analysis.PairEndpointJointProjectedTag
open MeasureTheory Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

theorem exists_jointSourceExpr {a₀ : Config m × Config 1} {K : ℕ→ℕ}
    (w : ∀ k,Fin (K k)→R3→ℂ)
    (G : ∀ k,Fin (K k)→PairEndpointExpression 𝓐 a₀)
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m) (ha : a₀∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    (r i : ℕ) {φ : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s)
    (hw : ∀ k j,HasWeight s (w k j)) :
    ∃ H : PairEndpointExpression 𝓐 a₀, ∀ lam {F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ},
      (∀ k < i,∀ j,(G k j).MatchesRight D d lam (F k j)) →
      (∀ k < i,∀ j,IsPairAdmissiblePolynomial V (d/D) (F k j) 0) →
      H.MatchesRight D d lam (fun p τ=>∫ y,inner ℂ (φ y)
        (pairSource mol D d r w F i p τ y)) := by
  have hγ₁ := (isConeExponent_tagExponent mol 1 d isDirectionCone_single le_rfl).smooth
  have hγ₂ := (isConeExponent_tagExponent mol 2 D hC (one_le_of_mem_pairNonparallel (hV' ha))).smooth
  choose I hI using fun (k : Fin i) (j : Fin (K k))=>
    (G k j).exists_jointProjectedInnerExpr mol hD hd hV hV' ha hγ₁ (-(k:ℤ)) (i+1-k)
      (show 2 ≤ i+1-(k:ℕ) by omega) hφ hs (hw k j)
  choose O hO using fun (k : Fin i) (j : Fin (K (i-1-k)))=>
    (G (i-1-k) j).exists_jointProjectedOuterExpr mol hD hd hV hV' ha hC hVC hγ₂ (-(r:ℤ)) ((k:ℕ)+2)
      (show 2 ≤ (k:ℕ)+2 by omega) hφ hs (hw _ j)
  refine ⟨(sum fun k=>sum (I k)).add (sum fun k : Fin i=>sum fun j=>
    (ratioPow (d/D) ((k:ℕ)+2)).mul (O k j)),?_⟩
  intro lam F hGF hF
  have hi (k : Fin i) := MatchesRight.sum (fun j=>hI k j lam (hGF k k.isLt j) (hF k k.isLt j))
  have ho (k : Fin i) := MatchesRight.sum (fun j=>(hO k j lam (hGF _ (by omega) j) (hF _ (by omega) j)).ratioPow ((k:ℕ)+2))
  have hh := (MatchesRight.sum hi).add (MatchesRight.sum ho)
  unfold MatchesRight at hh ⊢
  have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a₀,0), p.1∈V ∧ p.2<1 :=
    nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
  filter_upwards [hh,hn,self_mem_nhdsWithin] with p hp hpV hp0 τ
  let t := d/D*(1-p.2)
  have ht : t∈Ioo 0 (d/D) := ⟨mul_pos (div_pos hd hD) (sub_pos.2 hpV.2),
    by dsimp [t];nlinarith [mul_pos (div_pos hd hD) (show 0<p.2 from hp0)]⟩
  rw [(integral_inner_pairSource (mol:=mol) (i:=i) (w:=w) (F:=F) hC hD hd hV hV' hVC hs
    (fun k _ j=>hw k j) hF r hφ).2 p.1 hpV.1 t ht τ]
  simpa only [Finset.sum_range,Finset.smul_sum] using hp τ

end MolecularGround.PairEndpointExpression
