module

public import MolecularGround.Fractional.TrimerCylinderApproximation
public import MolecularGround.Fractional.TrimerCylinderPoincare

/-! Uniform site anchors for a low-cost even frame and its smooth approximant. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D) {f W : R3 → OrbitalFactorSpace} {ρ : R3 → ℝ}

def siteAllowance (D : ℝ) := 1000 * D * exp (-(1/5)*D)

lemma siteAllowance_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ D : ℝ in atTop, 100 * D^5 * siteAllowance D ≤ δ := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℝ) (1/5)
    (by norm_num)).const_mul 100000
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with D h
  unfold siteAllowance
  norm_num at h ⊢
  linarith

lemma site_subset (hg : ∀ i, ‖g.position i‖ ≤ D) (hD : 0 < D) (i : Fin 3) :
    Metric.ball (g.position i) (2*D/5) ⊆ Metric.closedBall 0 (12*D) := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  rw [Metric.mem_ball,dist_eq_norm] at hx
  linarith [norm_le_norm_sub_add x (g.position i),hg i]

lemma frameCost_nonneg (f : R3 → OrbitalFactorSpace) (x : R3) : 0 ≤ frameCost f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma anchor_energy (hd : 0 < D) (hg : ∀ i, ‖g.position i‖ ≤ D)
    (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x)
    (hfloor : ∀ᵐ x, ‖x‖ ≤ 12*D → ∀ i, exp (-2*dist x (g.position i))/128 ≤ ρ x)
    (hf : ContDiff ℝ ∞ f)
    (hcost : (∫ x in Metric.closedBall 0 (12*D), ρ x * frameCost f x) < 24/5 * bridgeScale D)
    (i : Fin 3) :
    (∫ x in Metric.ball (g.position i) (2*D/5), frameCost f x) ≤ siteAllowance D := by
  let S := Metric.ball (g.position i) (2*D/5)
  have hS := site_subset g hg hd i
  have hi := ((hr.mul (continuous_frameCost hf)).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall (0 : R3) (12*D)))
  have hk := ((continuous_frameCost hf).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall (0 : R3) (12*D))).mono_set hS
  have hle := (setIntegral_mono_set hi (ae_of_all _ fun x =>
    mul_nonneg (hp x) (frameCost_nonneg f x)) (ae_of_all _ fun _ => @hS _)).trans hcost.le
  let q := exp (-(4/5)*D)/128
  have hx : q * (∫ x in S, frameCost f x) ≤ 24/5 * bridgeScale D := by
    rw [← integral_const_mul]
    refine (integral_mono_ae (hk.const_mul q) (hi.mono_set hS) ?_).trans hle
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hfloor] with x hx hm
    have hb : ‖x‖ ≤ 12*D := by simpa [Metric.mem_closedBall] using hS hx
    apply mul_le_mul_of_nonneg_right _ (frameCost_nonneg f x)
    apply le_trans _ (hm hb i)
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by
      rw [Metric.mem_ball] at hx; linarith)) (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0 < q by unfold q; positivity)
  refine hx.trans ?_
  unfold bridgeScale siteAllowance q
  rw [show -(D) = -(4/5)*D+ -(1/5)*D by ring,exp_add]
  linarith [show 0 < D*exp (-(4/5)*D)*exp (-(1/5)*D) by positivity]

lemma mirror_anchor (he : W ∘ g.reflect =ᵐ[volume] W) (v : OrbitalFactorSpace) :
    (∫ x in Metric.ball (g.position 2) (3*D/10), ‖W x - v‖^2) =
      ∫ x in Metric.ball (g.position 1) (3*D/10), ‖W x - v‖^2 := by
  have hs : g.reflect ⁻¹' Metric.ball (g.position 1) (3*D/10) =
      Metric.ball (g.position 2) (3*D/10) := by
    ext x
    simp only [mem_preimage,Metric.mem_ball]
    rw [show g.position 1 = g.reflect (g.position 2) by
      rw [g.reflect_position];rfl,g.reflect_dist]
  symm
  rw [← g.oneBodyMirror_measurePreserving.setIntegral_preimage_emb
    g.oneBodyMirror.toHomeomorph.measurableEmbedding,hs]
  exact integral_congr_ae ((ae_restrict_of_ae he).mono fun x hx =>
    congrArg (fun y => ‖y-v‖^2) hx)

lemma integral_sq_triangle {A : Set R3} {v : OrbitalFactorSpace}
    (hf : IntegrableOn (fun x => ‖f x-v‖^2) A)
    (hw : IntegrableOn (fun x => ‖W x-v‖^2) A)
    (hi : IntegrableOn (fun x => ‖f x-W x‖^2) A) :
    (∫ x in A, ‖f x-v‖^2) ≤ 2*((∫ x in A, ‖f x-W x‖^2) + ∫ x in A, ‖W x-v‖^2) ∧
    (∫ x in A, ‖W x-v‖^2) ≤ 2*((∫ x in A, ‖f x-W x‖^2) + ∫ x in A, ‖f x-v‖^2) := by
  rw [← integral_add hi hw,← integral_add hi hf,← integral_const_mul,← integral_const_mul]
  constructor
  · exact integral_mono hf ((hi.add hw).const_mul 2) fun x => by
      nlinarith [norm_sub_le_norm_sub_add_norm_sub (f x) (W x) v,norm_nonneg (f x-v),
        sq_nonneg (‖f x-W x‖-‖W x-v‖)]
  exact integral_mono hw ((hi.add hf).const_mul 2) fun x => by
    have h := norm_sub_le_norm_sub_add_norm_sub (W x) (f x) v
    rw [norm_sub_rev (W x) (f x)] at h
    nlinarith [norm_nonneg (W x-v),sq_nonneg (‖f x-W x‖-‖f x-v‖)]

theorem frame_anchors (hD : 30 ≤ D) (hg : ∀ i, ‖g.position i‖ ≤ D)
    (hf : ContDiff ℝ ∞ f) (hw : LocallyMemLp univ W 2) (hu : ∀ᵐ x, ‖W x‖ = 1)
    (he : W ∘ g.reflect =ᵐ[volume] W)
    (hI : IntegrableOn (fun x => ‖f x-W x‖^2) (Metric.closedBall 0 (12*D)))
    (hε : (∫ x in Metric.closedBall 0 (12*D), ‖f x-W x‖^2) ≤ siteAllowance D)
    (hcost : ∀ i, (∫ x in Metric.ball (g.position i) (2*D/5), frameCost f x) ≤ siteAllowance D)
    {δ : ℝ} (hδ : 100*D^5*siteAllowance D ≤ δ) :
    ∃ v : Fin 3 → OrbitalFactorSpace, (∀ i, ‖v i‖ = 1) ∧ v 1 = v 2 ∧
      (∀ i, (∫ x in Metric.ball (g.position i) (3*D/10), ‖f x-v i‖^2) ≤ δ) ∧
      ∀ i, (∫ x in Metric.ball (g.position i) (3*D/10), ‖W x-v i‖^2) ≤ δ := by
  have hd : 0 < D := by linarith
  have ha : 0 < siteAllowance D := by unfold siteAllowance; positivity
  have h₁ : siteAllowance D ≤ D^5 * siteAllowance D :=
    le_mul_of_one_le_left ha.le (one_le_pow₀ (by linarith))
  let A (i : Fin 3) := Metric.ball (g.position i) (3*D/10)
  have hsub (i : Fin 3) {r : ℝ} (h : r ≤ 2*D/5) :
      Metric.ball (g.position i) r ⊆ Metric.closedBall 0 (12*D) :=
    (Metric.ball_subset_ball h).trans (site_subset g hg hd i)
  have hle {S : Set R3} (h : S ⊆ Metric.closedBall 0 (12*D)) :
      (∫ x in S, ‖f x-W x‖^2) ≤ siteAllowance D :=
    (setIntegral_mono_set hI (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => @h _)).trans hε
  have hfi (i : Fin 3) (v : OrbitalFactorSpace) : IntegrableOn (fun x => ‖f x-v‖^2) (A i) :=
    (((hf.continuous.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hwi (i : Fin 3) (v : OrbitalFactorSpace) : IntegrableOn (fun x => ‖W x-v‖^2) (A i) := by
    have hm := hw _ (subset_univ _) (isCompact_closedBall (0:R3) (12*D))
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0:R3) (12*D))) :=
      ⟨by rw [Measure.restrict_apply_univ];exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hv : MemLp (fun _ => v) 2 (volume.restrict (Metric.closedBall (0:R3) (12*D))) :=
      memLp_const _
    exact ((hm.sub hv).mono_measure (Measure.restrict_mono_set _ (hsub i (by linarith)))).integrable_norm_pow two_ne_zero
  have hs i : A i ⊆ Metric.closedBall 0 (12*D) := hsub i (by linarith)
  have ht i v := integral_sq_triangle (hfi i v) (hwi i v) (hI.mono_set (hs i))
  have hb (i : Fin 3) : ∃ v : OrbitalFactorSpace, ‖v‖ = 1 ∧
      (∫ x in A i, ‖W x-v‖^2) ≤ 22*D^5*siteAllowance D := by
    have hc := hcost i
    unfold frameCost at hc
    have hi (j : Fin 3) : IntegrableOn (fun x => ‖partialDeriv j f x‖^2) (Metric.ball (g.position i) (2*D/5)) :=
      (((contDiff_partialDeriv hf j).continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
    rw [integral_finsetSum _ (fun j _ => hi j)] at hc
    obtain ⟨v,hv,h⟩ := exists_site_anchor (g.position i) hf hD ha hc hu
      (hI.mono_set (hsub i (by linarith))) (hle (hsub i (by linarith)))
    change (∫ x in A i, ‖f x-v‖^2) ≤ _ at h
    exact ⟨v,hv,by linarith only [(ht i v).2,hle (hs i),h,h₁]⟩
  choose u hu' hu'' using hb
  let v (i : Fin 3) := if i = 2 then u 1 else u i
  have hh (i : Fin 3) : (∫ x in A i, ‖W x-v i‖^2) ≤ 22*D^5*siteAllowance D := by
    by_cases hi : i = 2
    · subst i
      exact (mirror_anchor g he (u 1)).trans_le (hu'' 1)
    simpa [v,hi] using hu'' i
  refine ⟨v,fun i => by unfold v;split <;> exact hu' _,rfl,fun i => ?_,fun i => ?_⟩
  · change (∫ x in A i, ‖f x-v i‖^2) ≤ _
    linarith only [(ht i (v i)).1,hle (hs i),hh i,hδ,h₁,ha]
  · change (∫ x in A i, ‖W x-v i‖^2) ≤ _
    linarith only [hh i,hδ,h₁,ha]

end MolecularGround.Fractional.Trimer
