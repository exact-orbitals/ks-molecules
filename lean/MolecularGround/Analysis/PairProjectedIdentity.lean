module
public import MolecularGround.Analysis.PairShiftedEquationTransfer
open MeasureTheory Filter Topology MvPolynomial Set
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

def pairProjection {K : ℕ→ℕ} (w : ∀ k,Fin (K k)→R3→ℂ)
    (F : ∀ k,Fin (K k)→(Config m×Config 1)×ℝ→ℝ→ℂ) (i : ℕ) (φ : R3→ℂ)
    (p : (Config m×Config 1)×ℝ) (τ : ℝ) : ℂ :=
  ∑ j,(∫ y,inner ℂ (φ y) (w i j y))*F i j p τ

lemma pairProjection_admissible {K : ℕ→ℕ} (w : ∀ k,Fin (K k)→R3→ℂ)
    {V : Set (Config m×Config 1)} {T : ℝ}
    (F : ∀ k,Fin (K k)→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairAdmissiblePolynomial V T (F k j) 0) (i : ℕ) (φ : R3→ℂ) :
    IsPairAdmissiblePolynomial V T (pairProjection w F i φ) 0 :=
  .sum fun j=>(hF i j).const_mul _

theorem SecondExpansion.level_projection_ode (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (K : ℕ→ℕ) (w : ∀ k,Fin (K k)→R3→ℂ)
    (hco : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w k j) k n X U) • w k j y)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    {V : Set (Config m×Config 1)} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hVC : ∀ a∈V,a.1∈C)
    (F : ∀ k,Fin (K k)→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (slow.rate/D) (F k j) 0)
    (hFc : ∀ k j,HasPairExpansion V D slow.rate (F k j) (fun n a=>E.shiftedLogPoly (w k j) k n a.1 a.2))
    (i : ℕ) {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ)
    {a : Config m×Config 1} (ha : a∈V) (hX : ‖a.1‖=1) (hU : ‖a.2‖=1)
    {t : ℝ} (ht : t∈Ioo 0 (slow.rate/D)) (τ : ℝ) :
    pairTransport D slow.rate slow.index i (pairProjection w F i φ) (a,t) τ =
      -(∫ y,inner ℂ (φ y) (pairSource mol D slow.rate slow.index w F i (a,t) τ y)) := by
  let d := slow.rate
  let H := pairProjection w F i φ
  let S := fun p τ=>∫ y,inner ℂ (φ y) (pairSource mol D d slow.index w F i p τ y)
  have hwLp k j := (hw k j).memLp hs.le
  have hTrans := E.projected_transport_sum hD hC hm levels inverse i (w i) (hwLp i) φ hφ.memLp hV hV' hVC
    (F i) (hF i) (hFc i) ha hX hU (fun n l₀ l=>hco i n l₀ l a.1 a.2 (hV' ha).2.1)
  have hSrc := E.projected_source_sum hD hC hm i K w hco hs hw hφ.memLp hV hV' hVC F hF hFc ha hX hU
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,pairTransport D d slow.index i H (a,t) τ+S (a,t) τ=0 := by
    filter_upwards [hTrans,hSrc,Ioo_mem_nhdsGT (div_pos slow.rate_pos hD)] with t hT hS ht τ
    have hs' := (hT τ).add (hS τ)
    have hz (n : ℕ) : (t^n:ℝ) • (∫ y,inner ℂ (φ y)
      (E.shiftedTransport i n (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y)))+
      (t^n:ℝ) • (∫ y,inner ℂ (φ y)
      (E.shiftedLower i n (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) a.1 a.2 (oneConfig y)))=0 := by
      have he := E.shiftedTransport_projected hD.ne' hC hm levels inverse i n
        (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) hX hU (hVC _ ha) (hV' ha).2.1 hφ
      have hp := E.shiftedTransport_memLp i n (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) a.1 a.2
      have hlower := E.shiftedLower_memLp hD.ne' hC hm levels inverse i n
        (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) (hVC _ ha) (hV' ha).2.1 hX hU
      rw [integral_inner_add hφ.memLp hp hlower] at he
      rw [←smul_add,he,smul_zero]
    rw [show _ = (fun _ : ℕ=>(0:ℂ)) from funext hz] at hs'
    have hz' := hs'.unique (hasSum_zero (α:=ℂ) (β:=ℕ))
    have hlin := pairTransport_linear_combination D d slow.index i
      (fun j=>∫ y,inner ℂ (φ y) (w i j y)) (F i) a t τ
      (fun j=>((hF i j).analyticAt_radial ha ht τ).differentiableAt)
    have hz'' : Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) •
       (pairTransport D d slow.index i H (a,t) τ+S (a,t) τ)=0 := by
      rw [smul_add,show H=fun p τ=>∑ j,(∫ y,inner ℂ (φ y) (w i j y))*F i j p τ from rfl,hlin]
      exact hz'
    exact (smul_eq_zero.1 hz'').resolve_left (Real.exp_ne_zero _)
  obtain ⟨R,hR,hzero⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  have hH := pairProjection_admissible w F hF i φ
  have hHa := (hH.reducedTransport hD slow.rate_pos slow.index i hV hV').congr
    (g:=pairTransport D d slow.index i H) fun b hb t ht τ=>pairTransport_eq_reduced hD slow.rate_pos _ _ _ _ ht.2 _
  have hS := (integral_inner_pairSource (mol:=mol) (i:=i) (w:=w) (F:=F) hC hD slow.rate_pos
    hV hV' hVC hs (fun k _ j=>hw k j) (fun k _ j=>hF k j) slow.index hφ.memLp).1
  have hAdm := hHa.add hS
  let p := min R (d/D)/2
  have hmin : 0 < min R (d/D) := lt_min hR (div_pos slow.rate_pos hD)
  have hp : p∈Ioo 0 (d/D) := by dsimp [p];exact ⟨by linarith,by linarith [min_le_right R (d/D)]⟩
  have hpR : p<R := by dsimp [p];linarith [min_le_left R (d/D)]
  have hvan : (fun t=>pairTransport D d slow.index i H (a,t) τ+S (a,t) τ)=ᶠ[𝓝 p] fun _=>0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p∈Ioo 0 R from ⟨hp.1,hpR⟩)] with t ht
    exact hzero ht τ
  exact eq_neg_of_add_eq_zero_left ((show AnalyticOnNhd ℝ
    (fun t=>pairTransport D d slow.index i H (a,t) τ+S (a,t) τ) (Ioo 0 (d/D)) from
      fun t ht=>hAdm.analyticAt_radial ha ht τ).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _=>analyticAt_const) isPreconnected_Ioo hp hvan ht)

end MolecularGround.PairConeInitial
