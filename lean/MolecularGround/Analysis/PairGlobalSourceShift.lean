module
public import MolecularGround.Analysis.PairGlobalLevelShift
open MeasureTheory Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround
open PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

/-- The shifted source at unit directions, where the equation is normalized. -/
def normalizedPairSource {K : ℕ→ℕ} (mol : Molecule) (D d : ℝ) (r : ℕ)
    (w : ∀ k,Fin (K k)→R3→ℂ) (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (i : ℕ) (φ : R3→ℂ) (p : 𝓐×ℝ) (τ : ℝ) : ℂ :=
  ∫ y,inner ℂ (φ y) (pairSource mol D d r w F i ((pairUnit p.1.1,pairUnit p.1.2),p.2) τ y)

theorem normalizedPairSource_admissible {K : ℕ→ℕ} (w : ∀ k,Fin (K k)→R3→ℂ)
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hu : ∀ a∈V,(pairUnit a.1,pairUnit a.2)∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    (r i : ℕ) {φ : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s)
    (hw : ∀ k j,HasWeight s (w k j)) (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (hF : ∀ k < i,∀ j,IsPairAdmissiblePolynomial V (d/D) (F k j) 0) :
    IsPairAdmissiblePolynomial V (d/D) (normalizedPairSource mol D d r w F i φ) 0 :=
  ((integral_inner_pairSource (mol:=mol) (i:=i) (w:=w) (F:=F) hC hD hd hV hV' hVC hs
    (fun k _ j=>hw k j) hF r hφ).1).comp_unit hV hV' hu

set_option maxHeartbeats 2000000 in

theorem exists_normalizedSourceShiftCharts {K : ℕ→ℕ} (w : ∀ k,Fin (K k)→R3→ℂ)
    (mol : Molecule) {D d : ℝ} (hD : 0<D) (hd : 0<d) {V : Set 𝓐}
    (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hu : ∀ a∈V,(pairUnit a.1,pairUnit a.2)∈V)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    (r i : ℕ) {φ : R3→ℂ} (hφ : MemLp φ 2 volume) {s : ℝ} (hs : 0<s)
    (hw : ∀ k j,HasWeight s (w k j)) (F F' : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairBoundedAdmissiblePolynomial V (d/D) (F k j) 0)
    (hF' : ∀ k < i,∀ j,IsPairAdmissiblePolynomial V (d/D) (F' k j) 0)
    (lam : ℝ) (hmatch : ∀ k < i,∀ j,∀ a∈V,∀ G : PairEndpointExpression 𝓐 a,
      G.MatchesRight D d 0 (F k j) → G.MatchesRight D d lam (F' k j))
    (a : 𝓐) (ha : a∈V) :
    ∃ G : PairEndpointExpression 𝓐 a,
      G.MatchesRight D d 0 (normalizedPairSource mol D d r w F i φ) ∧
      G.MatchesRight D d lam (normalizedPairSource mol D d r w F' i φ) := by
  let b := (pairUnit a.1,pairUnit a.2)
  have hb := hu a ha
  have hchart (k : ℕ) (j : Fin (K k)) :
      ∃ G : PairEndpointExpression 𝓐 b,G.MatchesRight D d 0 (F k j) := by
    obtain ⟨N,M,G,_,hG,_⟩ := exists_coherentEndpointCharts hD hd hV (hF k j)
    exact ⟨G b,hG b hb⟩
  choose G hG using hchart
  obtain ⟨H,hH⟩ := exists_jointSourceExpr (a₀:=b) w G mol hD hd hV hV' hb hC hVC r i hφ hs hw
  have h0 := hH 0 (F:=F) (fun k _ j=>hG k j) (fun k _ j=>(hF k j).admissible)
  have h1 := hH lam (F:=F') (fun k hk j=>hmatch k hk j b hb (G k j) (hG k j)) hF'
  refine ⟨H.compAngle (analyticAt_pairUnit_prod (hV' ha)),?_,?_⟩
  · exact h0.compUnit (hV' ha)
  · exact h1.compUnit (hV' ha)

end MolecularGround
