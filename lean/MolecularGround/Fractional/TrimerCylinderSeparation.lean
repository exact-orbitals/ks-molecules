module

public import MolecularGround.Fractional.TrimerCylinderAnchors
public import MolecularGround.Fractional.TrimerPhysicalAnchor
public import MolecularGround.Fractional.TrimerPhysicalSiteFloor
public import MolecularGround.Fractional.TrimerIonBridgePhysical

/-! Quantitative bridge separation for actual centered physical pairs. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R t : ℝ} (g : EquilateralTrimer D) {f W : R3 → OrbitalFactorSpace} {ρ : R3 → ℝ}

theorem smooth_two_cylinders (hd : 0 < D) (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x)
    {δ : ℝ} (h : SmoothPairEstimate g ρ δ) (hf : ContDiff ℝ ∞ f)
    {v : Fin 3 → OrbitalFactorSpace} (hv : ∀ i, ‖v i‖ = 1) (he : v 1 = v 2)
    (hc : 194/100 ≤ ‖v 0 - v 1‖ ^ 2)
    (ha : ∀ i, (∫ x in Metric.ball (g.position i) (3*D/10), ‖f x-v i‖^2) ≤ δ)
    (hb : ∀ i, (∫ x in Metric.ball (g.position i) (2*D/5), frameCost f x) ≤ δ) :
    24/5 * bridgeScale D ≤ ∫ x in Metric.closedBall 0 (12*D), ρ x * frameCost f x := by
  obtain ⟨C₁,h₁⟩ := h (pairLabels g 2) (Equiv.swap 0 2) rfl f hf v ha hb
  obtain ⟨C₂,h₂⟩ := h (pairLabels g 1) (Equiv.swap 0 1) rfl f hf v ha hb
  have hh₁ := C₁.lower (hv 1) (hv 0) (by rw [norm_sub_rev];exact hc) hd.le
  have hh₂ := C₂.lower (hv 0) (hv 2) (by change _ ≤ ‖v 0-v 2‖^2;rw [← he];exact hc) hd.le
  let B := Metric.closedBall (0:R3) (12*D)
  let F (x : R3) := ρ x * frameCost f x
  have hI : IntegrableOn F B :=
    (hr.mul (continuous_frameCost hf)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hs (i) : cylinderRegion g i ⊆ B := fun _ hx => window_subset g hx.1
  have hdis : Disjoint (cylinderRegion g 2) (cylinderRegion g 1) :=
    (disjoint_cylinderCell g (by decide : (2:Fin 3) ≠ 1)).mono inter_subset_right inter_subset_right
  have hsum := setIntegral_mono_set hI (ae_of_all _ fun x => mul_nonneg (hp x) (frameCost_nonneg f x))
    (ae_of_all _ fun _ => fun hx => Set.union_subset (hs 2) (hs 1) hx)
  rw [setIntegral_union hdis (measurable_cylinderRegion g 1) (hI.mono_set (hs 2)) (hI.mono_set (hs 1))] at hsum
  exact le_trans (by linarith only [hh₁,hh₂]) ((add_le_add h₁ h₂).trans hsum)

open ReciprocalCrossing

theorem eventually_physical_bridge_separation :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1/200000 ∧ ∀ᶠ D : ℝ in atTop,
      ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ (P : PhysicalPair g) (t : ℝ), 0 ≤ t → t ≤ t₀ →
      ∀ (ρ : R3 → ℝ) (ds : Fin 3 → R3 → ℝ), ρ =ᵐ[volume] P.density t →
        Continuous ρ → (∀ x, 0 ≤ ρ x) → HasH1Gradient (fun x => √(ρ x)) ds →
        BridgeEnergySeparation g ρ ds := by
  obtain ⟨τ,hτ,hupp⟩ := physical_centeredBridgeComparison.uniform_upper
  obtain ⟨_,_,hwin⟩ := physical_centeredBridgeComparison
  obtain ⟨R,hR⟩ := (PhysicalPair.eventually_sites (ε := 1/10000) (by norm_num)).exists
  obtain ⟨δ,hδ,hpair⟩ := eventually_smooth_pair
  let η := min δ (1/10^12)
  have hη : 0 < η := by unfold η;positivity
  refine ⟨min τ (1/200000),by positivity,min_le_right _ _,?_⟩
  filter_upwards [hupp,hwin (1/10000) (by norm_num),hR,hpair,siteAllowance_small hη,
    eventually_physical_site_floor,eventually_neutral_site_bound R,
    PhysicalPair.eventually_trial_factor,eventually_gt_atTop (2*R),eventually_gt_atTop (10*R),
    eventually_ge_atTop 30] with D hupp hwin h hpair hsmall hfl hN hF hD hR' h30
      g hg P t ht hτ' ρ ds he hr hp hs
  have hd : 0 < D := by linarith
  have ht' : t ≤ 1/200000 := hτ'.trans (min_le_right _ _)
  have hU := hupp g P t ht (hτ'.trans (min_le_left _ _))
  have hM := (h g P t ht (by linarith)).2
  have hS : 0 < bridgeScale D := by unfold bridgeScale;positivity
  refine ⟨4657/1000 * bridgeScale D,24/5 * bridgeScale D,by linarith,?_,?_⟩
  · obtain ⟨W,G,K,hW,hK⟩ := hF g P t ht (by linarith) ρ he hp ds hs
    have hEq : bridgeTrialCost g ρ = bridgeTrialCost g (P.density t) :=
      integral_congr_ae (he.mono fun x hx => by simp only [hx])
    exact ⟨W,G,K,hW,hK.trans (hEq.trans_le hU)⟩
  intro W dW hW hu hEven hG hI
  by_contra! hbad
  have hP : SmoothPairEstimate g ρ δ := by
    apply hpair g hg ρ ((P.integrable t).congr he.symm) hp
    filter_upwards [he,hwin g hg P] with x hx hh hw
    have h₁ := (abs_le.mp (hh hw).1).1
    have h₂ := (le_div_iff₀ (hydrogenSum_pos g x)).mp
      (show 9999/10000 ≤ contactSectorVectorDensity P.neutral x / hydrogenSum g x by linarith)
    rw [hx,PhysicalPair.density]
    linarith only [h₂,mul_le_mul_of_nonneg_right ht' (contactSectorVectorDensity_nonneg P.neutral x),
      mul_nonneg ht (contactSectorVectorDensity_nonneg P.ion x),hydrogenSum_pos g x]
  have ha : 0 < siteAllowance D := by unfold siteAllowance;positivity
  obtain ⟨f,hf,hi,hε,hcost⟩ := exists_smooth_frame (isCompact_closedBall 0 (12*D)) hr hp
    hW hI hbad ha
  have hc := anchor_energy g hd hg hr hp (by
    filter_upwards [he,hfl g hg P] with x hx hy hw i
    rw [hx]; exact hy hw t ht (by linarith) i) hf hcost
  obtain ⟨v,hv,hve,hfA,hwA⟩ := frame_anchors g h30 hg hf hW.memLp_two hu hEven hi hε hc hsmall
  have happrox := physical_site_approx g P ht ht' (hN g hg P) hW.memLp_two hu hv hve (by
    intro i
    have hsub : siteBall g R i ⊆ Metric.ball (g.position i) (3*D/10) :=
      Metric.closedBall_subset_ball (by linarith)
    have hm := hW.memLp_two _ (subset_univ _) (isCompact_closedBall (g.position i) (3*D/10))
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (g.position i) (3*D/10))) :=
      ⟨by rw [Measure.restrict_apply_univ];exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hi' := ((hm.sub (memLp_const (v i))).mono_measure
      (Measure.restrict_mono_set _ Metric.ball_subset_closedBall)).integrable_norm_pow two_ne_zero
    exact (setIntegral_mono_set hi' (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ => @hsub _)).trans ((hwA i).trans (min_le_right _ _)))
  have hch := happrox.chord hD hM (P.integrable t) (ae_of_all _ (P.nonneg ht (by linarith))) hu
    (fun z => by
      have hZ : (fun x => ρ x * ⟪z,W x⟫_ℝ ^ 2) =ᵐ[volume]
          (fun x => P.density t x * ⟪z,W x⟫_ℝ ^ 2) := he.mono fun x hx => by simp only [hx]
      exact ⟨(hG z).1.congr hZ,(integral_congr_ae hZ.symm).trans_le (hG z).2⟩)
  have hdδ : siteAllowance D ≤ δ := by
    have h₁ : siteAllowance D ≤ D^5 * siteAllowance D :=
      le_mul_of_one_le_left ha.le (one_le_pow₀ (by linarith))
    linarith only [ha,h₁,hsmall,show η ≤ δ from min_le_left _ _]
  exact hcost.not_ge (smooth_two_cylinders g hd hr hp hP hf hv hve hch
    (fun i => (hfA i).trans (min_le_left _ _)) (fun i => (hc i).trans hdδ))

end MolecularGround.Fractional.Trimer
