module
public import MolecularGround.Analysis.PairRegularVectorContinuation
public import MolecularGround.Analysis.PairLogPolyScaling
public import MolecularGround.Analysis.PairNonparallelScaling
public import MolecularGround.Analysis.PairAdmissibleSource
open Filter Topology MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma IsSmoothAnalyticSectionAt.analyticAt_radial {f : E×ℝ→ℂ} {a : E} {t : ℝ}
    (h : IsSmoothAnalyticSectionAt f a t) : AnalyticAt ℝ (fun s=>f (a,s)) t := by
  obtain ⟨N,α,k,hα,hk,he⟩ := h
  have hh : AnalyticAt ℝ (fun s=>∑ j : Fin N,α j a • k j (a,s)) t := by
    convert (Finset.analyticAt_sum (f:=fun (j : Fin N) s=>α j a • k j (a,s)) Finset.univ ?_) using 1
    · funext s; simp only [Finset.sum_apply]
    intro j _
    exact (show AnalyticAt ℝ (fun _ : ℝ=>α j a) t from analyticAt_const).smul ((hk j).comp (analyticAt_const.prod analyticAt_id))
  apply hh.congr
  have hc : Tendsto (fun s : ℝ=>(a,s)) (𝓝 t) (𝓝 (a,t)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hc.eventually he] with s hs
  exact hs.symm

lemma IsPairAdmissiblePolynomial.analyticAt_radial {V : Set E} {T : ℝ}
    {f : E×ℝ→ℝ→ℂ} {q : ℤ} (hf : IsPairAdmissiblePolynomial V T f q)
    {a : E} (ha : a∈V) {t : ℝ} (ht : t∈Set.Ioo 0 T) (τ : ℝ) :
    AnalyticAt ℝ (fun s=>f (a,s) τ) t := by
  obtain ⟨K,g,hg,he⟩ := hf
  have hh : AnalyticAt ℝ (fun s=>∑ j : Fin (K+1),τ^j.val • g j (a,s)) t := by
    convert (Finset.analyticAt_sum (f:=fun (j : Fin (K+1)) s=>τ^j.val • g j (a,s)) Finset.univ ?_) using 1
    · funext s; simp only [Finset.sum_apply]
    intro j _
    exact (show AnalyticAt ℝ (fun _ : ℝ=>τ^j.val) t from analyticAt_const).smul (((hg j).1 a ha t ht).analyticAt_radial)
  apply hh.congr
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (he a ha s hs τ).symm

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- True real-analytic continuation on the full ratio interval retains
the separate homogeneity of the double coefficients. -/
theorem SecondExpansion.continuation_unit (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (i : ℕ) (φ : R3→ℂ) (hφ : MemLp φ 2 volume)
    (F : (Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : IsPairAdmissiblePolynomial ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) (slow.rate/D) F 0)
    (he : ∀ a∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F (a,t) τ =
        pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ i n a.1 a.2) t)
    {a : Config m×Config 1} (ha : a∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m))
    {t : ℝ} (ht : t∈Set.Ioo 0 (slow.rate/D)) (τ : ℝ) :
    F ((pairUnit a.1,pairUnit a.2),t) τ=F (a,t) τ := by
  let b := (pairUnit a.1,pairUnit a.2)
  have hX := ha.2.1
  have hU := ha.2.2.1
  have hs : 0<‖a.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hX)
  have hu : 0<‖a.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hU)
  have hb : b∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) := by
    refine ⟨⟨?_,?_⟩,pairUnit_mem_pairNonparallel ha.2⟩
    · exact hC.smul_mem _ hs _ ha.1.1
    · exact smul_ne_zero hu.ne' hU
  have hc (n : ℕ) : E.shiftedLogPoly φ i n b.1 b.2=E.shiftedLogPoly φ i n a.1 a.2 :=
    E.shiftedLogPoly_smul φ hφ i n ha.1.1 ha.1.2 hs hu
  obtain ⟨R,hR,hRe⟩ := he a ha
  obtain ⟨S,hS,hSe⟩ := he b hb
  let T := slow.rate/D
  let p := min R (min S T)/2
  have hp : p∈Set.Ioo 0 T := by
    have hT := div_pos slow.rate_pos hD
    dsimp [p]
    constructor <;> linarith [lt_min hR (lt_min hS hT),min_le_left R (min S T), min_le_right R (min S T),min_le_right S T]
  have hpR : p<R := by
    dsimp [p]
    have hT := div_pos slow.rate_pos hD
    linarith [min_le_left R (min S T)]
  have hpS : p<S := by
    dsimp [p]
    linarith [(min_le_right R (min S T)).trans (min_le_left S T)]
  have hnear : (fun s=>F (b,s) τ)=ᶠ[𝓝 p] (fun s=>F (a,s) τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p∈Set.Ioo 0 (min R S) from ⟨hp.1,lt_min hpR hpS⟩)] with s hs
    have h1 := hRe s hs.1 (hs.2.trans_le (min_le_left _ _)) τ
    have h2 := hSe s hs.1 (hs.2.trans_le (min_le_right _ _)) τ
    simp_rw [hc] at h2
    rw [show pairPhaseResidue D slow.rate b=pairPhaseResidue D slow.rate a from pairPhaseResidue_unit ha.2] at h2
    exact (smul_right_injective ℂ (Real.exp_ne_zero _)) (h2.trans h1.symm)
  exact (show AnalyticOnNhd ℝ (fun s=>F (b,s) τ) (Set.Ioo 0 T) from
    fun s hs=>hF.analyticAt_radial hb hs τ).eqOn_of_preconnected_of_eventuallyEq
    (fun s hs=>hF.analyticAt_radial ha hs τ) isPreconnected_Ioo hp hnear ht

/-- Every admissible order-zero continuation agrees on the
whole interval with the log-free right-end factor times the initial
outer-log polynomial. -/
theorem SecondExpansion.leading_continuation_formula (E : SecondExpansion B W slow)
    (hD : 0 < D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume)
    {V : Set (Config m×Config 1)} (hV : V⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m))
    (F : (Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : IsPairAdmissiblePolynomial V (slow.rate/D) F 0)
    (he : ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F (a,t) τ =
        pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ 0 n a.1 a.2) t)
    {a : Config m×Config 1} (ha : a∈V) {t : ℝ} (ht : t∈Set.Ioo 0 (slow.rate/D)) (τ : ℝ) :
    F (a,t) τ=(pairLeadingReducedFactor D slow.rate slow.index (a,t):ℂ)*
      pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 a.1 a.2) := by
  let T := slow.rate/D
  let G := fun s : ℝ=>(pairLeadingReducedFactor D slow.rate slow.index (a,s):ℂ)*
    pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 a.1 a.2)
  obtain ⟨R,hR,hRe⟩ := he a ha
  obtain ⟨S,hS,hSe⟩ := E.leading_explicit_continuation hD hC hm levels inverse φ hφ a (hV ha)
  let p := min R (min S T)/2
  have hT : 0<T := div_pos slow.rate_pos hD
  have hp : p∈Set.Ioo 0 T := by
    have hmin : 0 < min R (min S T) := lt_min hR (lt_min hS hT)
    exact ⟨half_pos hmin,by dsimp [p]; linarith [(min_le_right R (min S T)).trans (min_le_right S T)]⟩
  have hpR : p<R := by dsimp [p]; linarith [min_le_left R (min S T)]
  have hpS : p<S := by dsimp [p]; linarith [(min_le_right R (min S T)).trans (min_le_left S T)]
  have hnear : (fun s=>F (a,s) τ)=ᶠ[𝓝 p] G := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p∈Set.Ioo 0 (min R S) from ⟨hp.1,lt_min hpR hpS⟩)] with s hs
    exact (smul_right_injective ℂ (Real.exp_ne_zero _))
      ((hRe s hs.1 (hs.2.trans_le (min_le_left _ _)) τ).trans
        (hSe s hs.1 (hs.2.trans_le (min_le_right _ _)) τ).symm)
  have hGa : AnalyticOnNhd ℝ G (Set.Ioo 0 T) := by
    intro s hs
    have h := (pairLeadingReducedFactor_analyticAt hD slow.rate_pos slow.index (hV ha).2 hs.1.le hs.2).comp
      (analyticAt_const.prod analyticAt_id)
    exact ((Complex.ofRealCLM.analyticAt _).comp h).mul analyticAt_const
  exact (show AnalyticOnNhd ℝ (fun s=>F (a,s) τ) (Set.Ioo 0 T) from
    fun s hs=>hF.analyticAt_radial ha hs τ).eqOn_of_preconnected_of_eventuallyEq
      hGa isPreconnected_Ioo hp hnear ht

end PairConeInitial
end MolecularGround
