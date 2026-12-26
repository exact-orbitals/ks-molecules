module
public import MolecularGround.Analysis.PairEndpointWeakTransfer
public import MolecularGround.Analysis.PairLeadingWeakVector
open MeasureTheory Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

lemma scalar_weak_equation {K : ℕ→ℕ} (mol : Molecule) {D d : ℝ}
    (hD : 0<D) (hd : 0<d) {V : Set 𝓐} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hVC : ∀ a∈V,a.1∈C)
    (w : ∀ k,Fin (K k)→R3→ℂ) (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (d/D) (F k j) 0)
    (e : ℝ) (r i : ℕ) (η : R3→ℝ) (hη : IsTest η) {a : 𝓐} (ha : a∈V)
    {t : ℝ} (ht : t∈Ioo 0 (d/D)) (τ : ℝ) :
    scalarWeakResidual mol D d e r i w F η a t τ =
      ∫ y, ((mol.oneElectron η y-e*η y) • ∑ j,F (i+1) j (a,t) τ*w (i+1) j y +
        η y • (∑ j,pairTransport D d r i (F i j) (a,t) τ*w i j y +
          pairSource mol D d r w F i (a,t) τ y)) := by
  let g : R3→ℝ := fun y=>mol.oneElectron η y-e*η y
  have hg : MemLp g 2 volume := by
    simpa only [g,sub_eq_add_neg,neg_mul] using hη.memLp_oneElectron mol (-e)
  have hηlp : MemLp η 2 volume := hη.memLp
  have hwLp k j := (hw k j).memLp hs.le
  have h1 : Integrable (fun y : R3=>g y • ∑ j,F (i+1) j (a,t) τ*w (i+1) j y) :=
    L2Limit.integrable_smul hg (memLp_finsetSum _ fun j _=>(hwLp (i+1) j).const_mul _)
  have h2 : Integrable (fun y : R3=>η y • ∑ j,pairTransport D d r i (F i j) (a,t) τ*w i j y) :=
    L2Limit.integrable_smul hηlp (memLp_finsetSum _ fun j _=>(hwLp i j).const_mul _)
  have hφ : MemLp (fun y=>(η y:ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hηlp
  have h3 := (isPairSpan_pairSource (mol:=mol) (i:=i) (w:=w) (F:=F) hC hD hd hV hV' hVC
    (fun k _ j=>hw k j) (fun k _ j=>hF k j) r).integrable_inner hs hφ ha ht τ
  simp only [PairConeInitial.real_inner_eq_smul] at h3
  change _ = ∫ y,(g y • _ + η y • (_+_))
  simp only [smul_add]
  change _ = ∫ y, (fun y=>g y • ∑ j,F (i+1) j (a,t) τ*w (i+1) j y) y + ((fun y=>η y • ∑ j,pairTransport D d r i (F i j) (a,t) τ*w i j y)+(fun y=>η y • pairSource mol D d r w F i (a,t) τ y)) y

  rw [integral_add h1 (h2.add h3)]
  simp only [Pi.add_apply]
  rw [integral_add h2 h3,scalarWeakResidual,add_assoc]
  congr 1
  · rw [show (fun y=>g y • ∑ j,F (i+1) j (a,t) τ*w (i+1) j y) =
        fun y=>∑ j,F (i+1) j (a,t) τ*(g y • w (i+1) j y) by
          funext y;rw [Finset.smul_sum];exact Finset.sum_congr rfl fun j _=>by simp [Complex.real_smul];ring,
        integral_finsetSum _ (fun j _=>(L2Limit.integrable_smul hg (hwLp (i+1) j)).const_mul _)]
    simp only [integral_const_mul]
    exact Finset.sum_congr rfl fun j _=>mul_comm _ _
  · congr 1
    rw [show (fun y=>η y • ∑ j,pairTransport D d r i (F i j) (a,t) τ*w i j y) =
        fun y=>∑ j,pairTransport D d r i (F i j) (a,t) τ*(η y • w i j y) by
          funext y;rw [Finset.smul_sum];exact Finset.sum_congr rfl fun j _=>by simp [Complex.real_smul];ring,
        integral_finsetSum _ (fun j _=>(L2Limit.integrable_smul hηlp (hwLp i j)).const_mul _)]
    simp only [integral_const_mul]
    exact Finset.sum_congr rfl fun j _=>mul_comm _ _

end MolecularGround.PairEndpointExpression

namespace MolecularGround.PairConeInitial
open PairEndpointExpression
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The weak equations of the family of coefficients hold for its globally admissible shift of the two
logarithms. -/
theorem SecondExpansion.shifted_higher_equation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (K : ℕ→ℕ) (w : ∀ k,Fin (K k)→R3→ℂ)
    (hco : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w k j) k n X U) • w k j y)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    {V : Set (Config m×Config 1)} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hVC : ∀ a∈V,a.1∈C)
    (F F' : ∀ k,Fin (K k)→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (slow.rate/D) (F k j) 0)
    (hF' : ∀ k j,IsPairAdmissiblePolynomial V (slow.rate/D) (F' k j) 0)
    (hFc : ∀ k j,HasPairExpansion V D slow.rate (F k j) (fun n a=>E.shiftedLogPoly (w k j) k n a.1 a.2))
    (lam : ℝ)
    (hG : ∀ a∈V,∃ G : ∀ k,Fin (K k)→PairEndpointExpression (Config m×Config 1) a,
      (∀ k j,(G k j).MatchesRight D slow.rate 0 (F k j)) ∧ (∀ k j,(G k j).MatchesRight D slow.rate lam (F' k j))) :
    ∀ i,∀ η : R3→ℝ,IsTest η → ∀ a∈V,‖a.1‖=1 → ‖a.2‖=1 →
      ∀ t∈Ioo 0 (slow.rate/D),∀ τ,
        ∫ y,((mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) •
          ∑ j,F' (i+1) j (a,t) τ*w (i+1) j y+
          η y • (∑ j,pairTransport D slow.rate slow.index i (F' i j) (a,t) τ*w i j y+
            pairSource mol D slow.rate slow.index w F' i (a,t) τ y))=0 := by
  intro i η hη a ha hX hU t ht τ
  obtain ⟨G,hG0,hG'⟩ := hG a ha
  have hz := shifted_residual_zero mol hD slow.rate_pos hV hV' ha hC hVC w G hs hw F F'
    hF hF' lam hG0 hG' (L+1/2*slow.rate^2) slow.index i η hη
    (fun t ht τ=>E.higher_weak_unshifted hD hC hm levels inverse K w hco hs hw hV hV' hVC F hF hFc i ha hX hU η hη ht τ)
    t ht τ
  rw [scalar_weak_equation mol hD slow.rate_pos hV hV' hC hVC w F' hs hw hF' _ _ _ η hη ha ht τ] at hz
  exact hz

end MolecularGround.PairConeInitial
