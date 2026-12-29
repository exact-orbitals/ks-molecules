module

public import MolecularGround.Fractional.TrimerCylinderTrace
public import MolecularGround.Fractional.TrimerCylinderChart

/-! The physical error term of each endpoint from a smooth frame and its site anchor. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R : ℝ} (g : EquilateralTrimer D) {f : R3 → OrbitalFactorSpace}

lemma endpoint_sq_integral (hD : 30 ≤ D) (hR : 8000*R^2 ≤ D)
    {a : ℝ} {i : Fin 3} (hpair : (i = 1 ∧ a = -D/4) ∨ (i = 2 ∧ a = D/4))
    (hf : ContDiff ℝ ∞ f) {v : OrbitalFactorSpace} {E : ℝ}
    (ha : (∫ x in Metric.ball (g.position i) (3*D/10), ‖f x-v‖^2) ≤ E)
    (hb : (∫ x in Metric.ball (g.position i) (2*D/5), frameCost f x) ≤ E) :
    (∫ u in Metric.closedBall (0 : DiskPlane) R, ‖f (pairChart g (u,a))-v‖^2) ≤ 4*E := by
  let U := Metric.closedBall (0 : DiskPlane) R
  let S := Metric.ball (g.position i) (3*D/10)
  let S' := Metric.ball (g.position i) (2*D/5)
  let F (x : R3) := 2 * (‖f x-v‖^2 + frameCost f x)
  have hd : 0 < D := by linarith
  have hF : Continuous F := by
    have := hf.continuous
    have := continuous_frameCost hf
    unfold F
    fun_prop
  have hn (x) : 0 ≤ frameCost f x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : ∀ u ∈ U, ∀ t ∈ Ioc a (a+1), pairChart g (u,t) ∈ S := by
    intro u hu t ht
    have h : ‖u‖ ≤ R := by simpa [U,Metric.mem_closedBall] using hu
    exact endpoint_mem g hD ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) h 2) (by norm_num : (0 : ℝ) ≤ 8000)).trans hR) hpair ht
  obtain ⟨hi,h⟩ := cylinder_integral g hd measurableSet_closedBall measurableSet_Ioc
    measurableSet_ball hm (F := F)
    ((hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall)
    (fun x _ => mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (hn _)))
  change IntegrableOn _ _ (volume.prod volume) at hi
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  have hu : Continuous (fun u => ‖f (pairChart g (u,a))-v‖^2) :=
    ((hf.continuous.comp ((continuous_pairChart g).comp
      (show Continuous (fun u : DiskPlane => (u,a)) by fun_prop))).sub continuous_const).norm.pow _
  refine (integral_mono (hu.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    hi.integral_prod_left (fun u => chart_trace g hf u a v)).trans (h.trans ?_)
  have hfi : IntegrableOn (frameCost f) S' := ((continuous_frameCost hf).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hs : S ⊆ S' := Metric.ball_subset_ball (by linarith)
  have hi' : IntegrableOn (fun x => ‖f x-v‖^2) S :=
    (((hf.continuous.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hc := (setIntegral_mono_set hfi (ae_of_all _ hn) (ae_of_all _ fun _ => @hs _)).trans hb
  unfold F
  rw [integral_const_mul,integral_add hi' (hfi.mono_set hs)]
  exact (mul_le_of_le_one_left (mul_nonneg (by norm_num) (add_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg hn)))
    (inv_le_one_of_one_le₀ (by linarith))).trans (by unfold S at *; linarith)

lemma endpoint_small (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {F : DiskPlane → OrbitalFactorSpace}, Continuous F →
      (∫ u in Metric.closedBall (0 : DiskPlane) R, ‖F u‖^2) ≤ 4*δ →
      (∫ u in Metric.closedBall (0 : DiskPlane) R, ‖F u‖) ≤ 1/10000 := by
  let U := Metric.closedBall (0 : DiskPlane) R
  let ε := 1/(10000*(volume.real U+1))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε^2,by positivity,fun {F} hf h => ?_⟩
  have h1 := hf.norm.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0 : DiskPlane) R)
  have h2 : IntegrableOn (fun u => ‖F u‖^2) U :=
    (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h3 : IntegrableOn (fun _ => 4*ε^2) U :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have he := integral_mono (h1.const_mul (4*ε)) (h2.add h3)
    (fun u => show 4*ε*‖F u‖ ≤ ‖F u‖^2+4*ε^2 by nlinarith [sq_nonneg (‖F u‖-2*ε)])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add h2 h3,setIntegral_const,smul_eq_mul] at he
  have hε' : ε * (volume.real U + 1) = 1/10000 := by unfold ε;field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*ε)
  linarith only [he,h,congrArg (fun x => 4*ε*x) hε']

theorem exists_endpoint_threshold (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D : ℝ} (g : EquilateralTrimer D), 30 ≤ D → 8000*R^2 ≤ D →
      ∀ {a : ℝ} {i : Fin 3}, (i = 1 ∧ a = -D/4) ∨ (i = 2 ∧ a = D/4) →
      ∀ {f : R3 → OrbitalFactorSpace}, ContDiff ℝ ∞ f →
      ∀ {v : OrbitalFactorSpace},
      (∫ x in Metric.ball (g.position i) (3*D/10), ‖f x-v‖^2) ≤ δ →
      (∫ x in Metric.ball (g.position i) (2*D/5), frameCost f x) ≤ δ →
      (∫ u in Metric.closedBall (0 : DiskPlane) R,
        diskConductance D u * ‖f (pairChart g (u,a))-v‖) ≤ bridgeScale D / 2000 := by
  obtain ⟨δ,hδ,h⟩ := endpoint_small R
  refine ⟨δ,hδ,fun {D} g hD hR {a} {i} hpair {f} hf {v} ha hb => ?_⟩
  let F (u : DiskPlane) := f (pairChart g (u,a))-v
  have hF : Continuous F := (hf.continuous.comp ((continuous_pairChart g).comp
    (show Continuous (fun u : DiskPlane => (u,a)) by fun_prop))).sub continuous_const
  have hd : 0 < D := by linarith
  have hi := h hF (endpoint_sq_integral g hD hR hpair hf ha hb)
  have hc : Continuous (diskConductance D) := by unfold diskConductance;fun_prop
  have hin := hF.norm.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 R)
  have hl := integral_mono ((hc.mul hF.norm).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall 0 R)) (hin.const_mul (2/5 * D * exp (-D)))
    (fun u => mul_le_mul_of_nonneg_right (show diskConductance D u ≤ _ from
      mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖u‖]))) (norm_nonneg _))
  rw [integral_const_mul] at hl
  unfold bridgeScale
  exact hl.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans
    (by linarith [show 0 < D*exp (-D) by positivity]))

end MolecularGround.Fractional.Trimer
