module
public import MolecularGround.Analysis.PairLeadingLimit
public import MolecularGround.Analysis.PairLeadingPhaseLimit
public import MolecularGround.Analysis.PairLeadingPrimitiveEquation
open MvPolynomial MeasureTheory Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- A primitive with zero derivative and a prescribed finite endpoint
limit has that value everywhere in its positive interval. -/
theorem pairPrimitive_const_from_limit (F : ℝ→ℂ) (v : ℂ) {R : ℝ}
    (hR : 0<R) (hd : ∀ t,0<t → t<R → HasDerivAt F 0 t)
    (hlim : Tendsto F (𝓝[>] 0) (𝓝 v)) :
    ∀ t,0<t → t<R → F t=v := by
  have hDc : DifferentiableOn ℝ F (Set.Ioo 0 R) :=
    fun t ht=>(hd t ht.1 ht.2).differentiableAt.differentiableWithinAt
  have hz : ∀ t∈Set.Ioo 0 R,deriv F t=0 :=
    fun t ht=>(hd t ht.1 ht.2).deriv
  intro t ht htR
  have he : ∀ s∈Set.Ioo 0 R,F s=F t :=
    fun s hs=>isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hDc hz hs ⟨ht,htR⟩
  have hconst : Tendsto F (𝓝[>] 0) (𝓝 (F t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    exact (he s hs).symm
  exact tendsto_nhds_unique hconst hlim

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The leading scalar projection equals an explicit globally
defined phase times the initial polynomial in the independent
characteristic logarithm. The identity is proved near ratio zero,
where the original physical expansion converges. -/
theorem SecondExpansion.exists_leadingCharacteristic_continuation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ)
    {X : Config m} {U : Config 1}
    (hX : X∈C) (ha : (X,U)∈pairNonparallel m) :
    ∃ R>0, ∀ τ t,0<t → t<R →
      let c := fun n=>E.shiftedLogPoly φ 0 n X U
      let F := pairPhysicalFactor D slow.rate slow.index 0 (X,U)
      pairCharacteristicSum D slow.rate τ c t=(F t:ℂ)*pairLogEval 0 τ (c 0) := by
  let c := fun n=>E.shiftedLogPoly φ 0 n X U
  let d := slow.rate
  let F := pairPhysicalFactor D d slow.index 0 (X,U)
  have hd : 0<d := slow.rate_pos
  have hU : U∈({0}ᶜ:Set (Config 1)) := ha.2.1
  have hXU : (X,U)∈C ×ˢ ({0}ᶜ:Set (Config 1)) := ⟨hX,hU⟩
  obtain ⟨R,hR,hpr⟩ := E.exists_leadingPrimitiveEquation hD hC hm levels inverse hφ hX ha
  obtain ⟨K,hcs,hK,hg⟩ := E.allOrderGrowth hD.ne' hC hm levels inverse 0 φ hφ.memLp
  have hgeom : PairGeometric c := hg (X,U) hXU []
  have hfree (n : ℕ) : pderiv 0 (c n)=0 := by
    have hXu : pairUnit X∈C := hC.smul_mem _
      (inv_pos.2 (norm_pos_iff.2 ha.1)) _ hX
    have hUu : pairUnit U∈({0}ᶜ:Set (Config 1)) := by
      change pairUnit U≠0
      intro h
      have hh := pairUnit_norm U ha.2.1
      rw [h,norm_zero] at hh
      norm_num at hh
    have he := E.leadingLogPoly_all_innerDeriv_zero hD.ne' hC hm levels inverse
      (pairUnit_norm X ha.1) (pairUnit_norm U ha.2.1) hXu hUu hφ n
    simpa only [c,E.shiftedLogPoly_unit φ hφ.memLp _ _ hC hm hX hU] using he
  obtain ⟨hFc,hF0⟩ := pairPhysicalFactor_zero_continuous hD hd slow.index ha
  let S := min R (d/D)
  have hS : 0<S := lt_min hR (div_pos hd hD)
  refine ⟨S,hS,fun τ t ht htS=>?_⟩
  have hlim := pairCharacteristicSum_tendsto_zero D d τ hd c (fun n=>hK n (X,U) hXU) hgeom hfree
  have hFlim : Tendsto (fun s=>((F s:ℝ):ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hh : ContinuousAt (fun s=>((F s:ℝ):ℂ)) 0 := Complex.continuous_ofReal.continuousAt.comp hFc
    have hh' : Tendsto (fun s=>((F s:ℝ):ℂ)) (𝓝[>] 0) (𝓝 ((F 0:ℝ):ℂ)) := hh.continuousWithinAt
    simpa only [F,hF0,Complex.ofReal_one] using hh'
  have hlim' : Tendsto (fun s=>pairCharacteristicSum D d τ c s/(F s:ℂ)) (𝓝[>] 0)
      (𝓝 (pairLogEval 0 τ (c 0))) := by
    have hh := hlim.div hFlim one_ne_zero
    change Tendsto (fun s=>pairCharacteristicSum D d τ c s/(F s:ℂ)) _ _ at hh
    simpa using hh
  have hc := pairPrimitive_const_from_limit _ _ hS (fun s hs hsS=>
    hpr τ s hs (hsS.trans_le (min_le_left _ _))) hlim' t ht htS
  have hFpos := pairPhysicalFactor_pos hD hd slow.index 0 (X,U) ht
    (htS.trans_le (min_le_right _ _))
  have hn : (F t:ℂ)≠0 := by exact_mod_cast hFpos.ne'
  exact (div_eq_iff hn).1 hc |>.trans (mul_comm _ _)

end PairConeInitial
end MolecularGround
