module

public import MolecularGround.Fractional.TrimerCylinderEndpoints

/-! One physical cylinder for a smooth approximant to the occupied frame. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R : ℝ} (g : EquilateralTrimer D) {f : R3 → OrbitalFactorSpace}
    {ρ : R3 → ℝ}

def cylinderRegion (i : Fin 3) := middleWindow g ∩ cylinderCell g i

lemma measurable_window : MeasurableSet (middleWindow g) := by
  unfold middleWindow
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop))

lemma measurable_cylinderRegion (i : Fin 3) : MeasurableSet (cylinderRegion g i) :=
  (measurable_window g).inter (measurable_cylinderCell g i)

lemma window_subset : middleWindow g ⊆ Metric.closedBall 0 (12*D) :=
  fun x hx => by rw [Metric.mem_closedBall,dist_zero_right];exact hx.1

lemma cylinder_lower_profile (hd : 0 < D) (hg : ∀ i, ‖g.position i‖ ≤ D)
    (hρ : ∀ᵐ x, x ∈ middleWindow g → 999/1000 * hydrogenSum g x ≤ ρ x)
    (G : EquilateralTrimer D) (e : Equiv.Perm (Fin 3)) (he : G.position = g.position ∘ e)
    (hR : 8000*R^2 ≤ D) :
    ∀ᵐ u ∂volume.restrict (Metric.closedBall (0 : DiskPlane) R),
    ∀ᵐ l ∂volume.restrict (Ioc (-D/4) (D/4)),
      99/100 * π⁻¹ * exp (-D) * exp (-2*‖u‖^2) * (2*cosh (1999/1000*l)) ≤
        ρ (pairChart G (u,l)) := by
  have h : ∀ᵐ z : BridgePlane ∂volume, pairChart G z ∈ middleWindow g →
      999/1000 * hydrogenSum g (pairChart G z) ≤ ρ (pairChart G z) :=
    (pairChart_quasi G hd).ae hρ
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) h)] with u hu h₁
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h₁] with l hl h₂
  have hx : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall] using hu
  have hu' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (by norm_num : (0 : ℝ) ≤ 8000)).trans hR
  have h₃ := h₂ (cylinder_chart_mem g hd hg G e he hu' hl).1
  have h₄ := hydrogenSum_cylinder g G e he hl hu'
  have hp : 0 < π⁻¹ * exp (-D) * exp (-2*‖u‖^2) * cosh (1999/1000*l) := by
    have := cosh_pos (1999/1000*l)
    positivity
  linarith only [h₃,h₄,hp]

theorem cylinder_slope_cost (hd : 0 < D) (hg : ∀ i, ‖g.position i‖ ≤ D)
    (hi : Integrable ρ) (hp : ∀ x, 0 ≤ ρ x)
    (G : EquilateralTrimer D) (e : Equiv.Perm (Fin 3)) (he : G.position = g.position ∘ e)
    (hR : 8000*R^2 ≤ D) (hf : ContDiff ℝ ∞ f) :
    Integrable (fun z : BridgePlane => ρ (pairChart G z) * ‖chartSlope G f z.1 z.2‖^2)
      ((volume.restrict (Metric.closedBall (0 : DiskPlane) R)).prod
        (volume.restrict (Ioc (-D/4) (D/4)))) ∧
    (∫ u in Metric.closedBall (0 : DiskPlane) R,
      D * ∫ t in Ioc (-D/4) (D/4), ρ (pairChart G (u,t)) * ‖chartSlope G f u t‖^2) ≤
      ∫ x in cylinderRegion g (e 0), ρ x * frameCost f x := by
  let S := cylinderRegion g (e 0)
  let U := Metric.closedBall (0 : DiskPlane) R
  let I := Ioc (-D/4) (D/4)
  have hS := measurable_cylinderRegion g (e 0)
  have hx : S ⊆ Metric.closedBall (0 : R3) (12*D) := fun _ h => window_subset g h.1
  have ha := hi.integrableOn.mul_continuousOn_of_subset (continuous_frameCost hf).continuousOn
    hS (isCompact_closedBall _ _) hx
  have hm (u : DiskPlane) (hu : u ∈ U) (l : ℝ) (hl : l ∈ I) : pairChart G (u,l) ∈ S := by
    have h : ‖u‖ ≤ R := by simpa [U,Metric.mem_closedBall] using hu
    exact cylinder_chart_mem g hd hg G e he ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num : (0:ℝ) ≤ 8000)).trans hR) hl
  obtain ⟨hj,hb⟩ := cylinder_integral G hd measurableSet_closedBall measurableSet_Ioc hS hm ha
    (fun x _ => mul_nonneg (hp x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  change IntegrableOn _ _ (volume.prod volume) at hj
  rw [IntegrableOn,← Measure.prod_restrict] at hj
  let μ := (volume.restrict U).prod (volume.restrict I)
  have hmρ : AEStronglyMeasurable (fun z => ρ (pairChart G z)) μ :=
    (hi.aestronglyMeasurable.comp_quasiMeasurePreserving (pairChart_quasi G hd)).mono_measure
      (by unfold μ;rw [Measure.prod_restrict];exact Measure.restrict_le_self)
  have hle (z : BridgePlane) := mul_le_mul_of_nonneg_left
    (chartSlope_bound G (f := f) z.1 z.2) (hp (pairChart G z))
  have hk := hj.mono_nonneg (hmρ.mul ((continuous_chartSlope G hf).norm.pow 2).aestronglyMeasurable)
    (ae_of_all _ fun z => mul_nonneg (hp _) (sq_nonneg _)) (ae_of_all _ hle)
  refine ⟨hk,?_⟩
  rw [integral_const_mul]
  have hh := integral_mono hk hj hle
  rw [integral_prod _ hk,integral_prod _ hj] at hh
  exact (mul_le_mul_of_nonneg_left (hh.trans hb) hd.le).trans_eq (mul_inv_cancel_left₀ hd.ne' _)


def SmoothPairEstimate (g : EquilateralTrimer D) (ρ : R3 → ℝ) (δ : ℝ) : Prop :=
  ∀ (G : EquilateralTrimer D) (e : Equiv.Perm (Fin 3)), G.position = g.position ∘ e →
    ∀ (f : R3 → OrbitalFactorSpace), ContDiff ℝ ∞ f →
    ∀ (v : Fin 3 → OrbitalFactorSpace),
    (∀ i, (∫ x in Metric.ball (g.position i) (3*D/10), ‖f x-v i‖^2) ≤ δ) →
    (∀ i, (∫ x in Metric.ball (g.position i) (2*D/5), frameCost f x) ≤ δ) →
    ∃ C : Cylinder D ρ (v (e 1)) (v (e 2)), C.energy ≤
      ∫ x in cylinderRegion g (e 0), ρ x * frameCost f x

set_option maxHeartbeats 650000 in
theorem eventually_smooth_pair :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
    (∀ i, ‖g.position i‖ ≤ D) → ∀ ρ : R3 → ℝ, Integrable ρ → (∀ x, 0 ≤ ρ x) →
    (∀ᵐ x, x ∈ middleWindow g → 999/1000 * hydrogenSum g x ≤ ρ x) →
    SmoothPairEstimate g ρ δ := by
  obtain ⟨R,_,hm⟩ := exists_conductance_disk
  obtain ⟨δ,hδ,hept⟩ := exists_endpoint_threshold R
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 30,eventually_ge_atTop (8000*R^2)]
    with D hD hR g hg ρ hi hp hρ G e he f hf v ha hb
  have hd : 0 < D := by linarith
  let U := Metric.closedBall (0 : DiskPlane) R
  let I := Ioc (-D/4) (D/4)
  let V (a : ℝ) (i : Fin 3) (u : DiskPlane) := ‖f (pairChart G (u,a)) - v (e i)‖
  have hc (a i) : Continuous (V a i) :=
    ((hf.continuous.comp ((continuous_pairChart G).comp
      (show Continuous (fun u : DiskPlane => (u,a)) by fun_prop))).sub continuous_const).norm
  have hV (a i) : IntegrableOn (fun u => diskConductance D u * V a i u) U :=
    (((show Continuous (diskConductance D) by unfold diskConductance;fun_prop).mul
      (hc a i)).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hA (i) : (∫ x in Metric.ball (G.position i) (3*D/10), ‖f x-v (e i)‖^2) ≤ δ := by
    rw [he];exact ha _
  have hB (i) : (∫ x in Metric.ball (G.position i) (2*D/5), frameCost f x) ≤ δ := by
    rw [he];exact hb _
  have hl := hept G hD hR (Or.inl ⟨rfl,rfl⟩) hf (hA 1) (hB 1)
  have hr := hept G hD hR (Or.inr ⟨rfl,rfl⟩) hf (hA 2) (hB 2)
  obtain ⟨hcost,hE⟩ := cylinder_slope_cost g hd hg hi hp G e he hR hf
  refine ⟨{ disk := U
            chart := fun u l => pairChart G (u,l)
            deriv := chartSlope G f
            left := fun u => f (pairChart G (u,-D/4))
            right := fun u => f (pairChart G (u,D/4))
            p := diskConductance D
            pInt := (diskConductance_integrable D).integrableOn
            pMass := hm D hd
            errInt := ?_
            err := ?_
            energyInt := hcost.integral_prod_left.const_mul D
            slices := ?_ },hE⟩
  · simp_rw [mul_add]
    exact (hV (-D/4) 1).add (hV (D/4) 2)
  · change (∫ u in U, diskConductance D u * (V (-D/4) 1 u + V (D/4) 2 u)) ≤ _
    simp_rw [mul_add]
    rw [integral_add (hV (-D/4) 1) (hV (D/4) 2)]
    exact (add_le_add hl hr).trans_eq (by ring)
  have hmρ : AEStronglyMeasurable (fun z => ρ (pairChart G z))
      ((volume.restrict U).prod (volume.restrict I)) :=
    (hi.aestronglyMeasurable.comp_quasiMeasurePreserving (pairChart_quasi G hd)).mono_measure
      (by rw [Measure.prod_restrict];exact Measure.restrict_le_self)
  filter_upwards [hmρ.prodMk_left,cylinder_lower_profile g hd hg hρ G e he hR,hcost.prod_right_ae]
    with u hu hL hF
  obtain ⟨hpos,hint,hres⟩ := cylinder_resistance hd u hu hL
  refine ⟨by unfold diskConductance; positivity,hres,hpos,?_,?_,chart_integral G hf u (by linarith)⟩
  · have hc' : Continuous (chartSlope G f u) := by
      have h : Continuous (fun t : ℝ => pairChart G (u,t)) :=
        (continuous_pairChart G).comp (show Continuous (fun t : ℝ => (u,t)) by fun_prop)
      unfold chartSlope
      exact ((hf.continuous_fderiv (by simp)).comp h).clm_apply continuous_const
    refine (memLp_two_iff_integrable_sq ((continuous_sqrt.comp_aestronglyMeasurable hu).mul hc'.norm.aestronglyMeasurable)).mpr ?_
    exact hF.congr (hpos.mono fun l h => by
      change _ = (√(ρ (pairChart G (u,l))) * ‖chartSlope G f u l‖)^2
      rw [mul_pow,sq_sqrt h.le])
  · refine (memLp_two_iff_integrable_sq (continuous_sqrt.comp_aestronglyMeasurable hu).inv₀).mpr ?_
    exact hint.congr (hpos.mono fun l h => by
      change _ = (√(ρ (pairChart G (u,l))))⁻¹ ^ 2
      rw [inv_pow,sq_sqrt h.le])

end MolecularGround.Fractional.Trimer
