module

public import MolecularGround.Fractional.TrimerCylinderSmooth

/-! Smooth approximation on a compact window with the actual density weight. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {ρ : R3 → ℝ} {W : R3 → OrbitalFactorSpace} {dW : Fin 3 → R3 → OrbitalFactorSpace}
  {B : Set R3}

private lemma sq_indicator_integral (hB : MeasurableSet B) (hp : ∀ x, 0 ≤ ρ x)
    (v : Fin 3 → R3 → OrbitalFactorSpace)
    (hi : ∀ i, MemLp (fun x => B.indicator (fun x => √(ρ x)) x • v i x) 2 volume) :
    (∑ i, ∫ x, ‖B.indicator (fun x => √(ρ x)) x • v i x‖ ^ 2) =
      ∫ x in B, ρ x * ∑ i, ‖v i x‖ ^ 2 := by
  rw [← integral_finsetSum _ (fun i _ => (hi i).integrable_norm_pow two_ne_zero),
    ← integral_indicator hB]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ B
  · simp [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (hp x),Finset.mul_sum]
  · simp [hx]

theorem exists_smooth_frame (hB : IsCompact B) (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x)
    (hw : IsLocalH1 univ W dW)
    (hi : Integrable (fun x => ρ x * ∑ i, ‖dW i x‖ ^ 2)) {T : ℝ}
    (ht : (∫ x, ρ x * ∑ i, ‖dW i x‖ ^ 2) < T) {η : ℝ} (hη : 0 < η) :
    ∃ f : R3 → OrbitalFactorSpace, ContDiff ℝ ∞ f ∧
      IntegrableOn (fun x => ‖f x-W x‖ ^ 2) B ∧
      (∫ x in B, ‖f x-W x‖ ^ 2) ≤ η ∧
      (∫ x in B, ρ x * frameCost f x) < T := by
  obtain ⟨ζ,hζ,hs,_,V,hV,hBV,hone⟩ := exists_cutoff_eq_one isOpen_univ hB (subset_univ _)
  let G (i : Fin 3) (x : R3) := ζ x • dW i x + partialDeriv i ζ x • W x
  have hG : HasH1Gradient (fun x => ζ x • W x) G :=
    hw.weak.hasH1Gradient_smul hw.memLp_two hw.gradient hζ hs
  obtain ⟨u,hu,hf,hg,-⟩ := hG.exists_smoothing
  let w := B.indicator (fun x => √(ρ x))
  obtain ⟨C,hC,hc⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B, ‖√(ρ x)‖ ≤ C := by
    obtain ⟨C,hC⟩ := hB.exists_bound_of_continuousOn hr.sqrt.continuousOn
    exact ⟨max C 0,le_max_right _ _,fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have hbound (x) (_ : x ∈ (univ : Set R3)) : |w x| ≤ C := by
    by_cases hx : x ∈ B
    · simpa [w,hx] using hc x hx
    · simpa [w,hx] using hC
  have hm : AEStronglyMeasurable w volume := hr.sqrt.aestronglyMeasurable.indicator hB.measurableSet
  have hl (i) := (hg i).mono_univ.smul hm hbound
  have hlim := tendsto_finsetSum Finset.univ fun i _ => (hl i).tendsto_integral_sq
  have hcost : (∑ i, ∫ x, ‖w x • G i x‖^2) < T := by
    unfold w
    rw [sq_indicator_integral hB.measurableSet hp G (fun i => (hl i).memLp_limit)]
    have he : (∫ x in B, ρ x * ∑ i, ‖G i x‖^2) = ∫ x in B, ρ x * ∑ i, ‖dW i x‖^2 := by
      apply setIntegral_congr_fun hB.measurableSet
      intro x hx
      have hloc : ζ =ᶠ[𝓝 x] fun _ => 1 :=
        Filter.eventually_of_mem (hV.mem_nhds (hBV hx)) fun y hy => hone y hy
      have hd (i) : partialDeriv i ζ x = 0 := by rw [partialDeriv,hloc.fderiv_eq];simp
      simp [G,hd,hone _ (hBV hx)]
    rw [he]
    exact (setIntegral_le_integral hi (ae_of_all _ fun x => mul_nonneg (hp x)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_lt ht
  obtain ⟨k,hk,hk'⟩ := ((hlim.eventually (gt_mem_nhds hcost)).and
    (hf.tendsto_integral_sq_sub.eventually (gt_mem_nhds hη))).exists
  have hj : Integrable (fun x => ‖u k x-ζ x • W x‖^2) :=
    ((hf.memLp k).sub hf.memLp_limit).integrable_norm_pow two_ne_zero
  have he : (fun x => ‖u k x-ζ x • W x‖^2) =ᵐ[volume.restrict B] (fun x => ‖u k x-W x‖^2) :=
    (ae_restrict_mem hB.measurableSet).mono fun x hx => by simp [hone _ (hBV hx)]
  refine ⟨u k,hu k,hj.integrableOn.congr he,?_,?_⟩
  · rw [← integral_congr_ae he]
    exact (setIntegral_le_integral hj (ae_of_all _ fun _ => sq_nonneg _)).trans hk'.le
  · unfold frameCost
    rw [← sq_indicator_integral hB.measurableSet hp (fun i => partialDeriv i (u k))
      (fun i => (hl i).memLp k)]
    exact hk

end MolecularGround.Fractional.Trimer
