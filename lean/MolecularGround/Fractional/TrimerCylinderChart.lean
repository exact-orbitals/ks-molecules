module

public import MolecularGround.Fractional.TrimerCylinderGeometry

/-! Integral comparison for a subset of a pair chart. -/

open Filter MeasureTheory Real Set Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D)

theorem cylinder_integral (hd : 0 < D) {U : Set DiskPlane} (hU : MeasurableSet U)
    {I : Set ℝ} (hI : MeasurableSet I) {S : Set R3} (hS : MeasurableSet S)
    (hm : ∀ u ∈ U, ∀ t ∈ I, pairChart g (u,t) ∈ S)
    {F : R3 → ℝ} (hi : IntegrableOn F S) (hp : ∀ x ∈ S, 0 ≤ F x) :
    IntegrableOn (fun z => F (pairChart g z)) (U ×ˢ I) ∧
    (∫ u in U, ∫ t in I, F (pairChart g (u,t))) ≤ D⁻¹ * ∫ x in S, F x := by
  let G := fun z => S.indicator F (pairChart g z)
  have hF := (integrable_indicator_iff hS).mpr hi
  have hG : Integrable G := by
    change Integrable ((S.indicator F) ∘ pairChart g)
    apply Integrable.comp_measurable _ (pairChart_measurable g)
    rw [map_pairChart g hd]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have he : Set.EqOn (fun z => F (pairChart g z)) G (U ×ˢ I) := fun z hz =>
    (indicator_of_mem (hm _ hz.1 _ hz.2) F).symm
  have hj := hG.integrableOn.congr (he.symm.eventuallyEq_of_mem (ae_restrict_mem (hU.prod hI)))
  refine ⟨hj,?_⟩
  rw [← setIntegral_prod (μ := volume) (ν := volume) (fun z => F (pairChart g z)) hj,
    setIntegral_congr_fun (hU.prod hI) he]
  refine (setIntegral_le_integral hG (ae_of_all _ fun z =>
    indicator_nonneg (fun x hx => hp x hx) (pairChart g z))).trans_eq ?_
  exact (integral_pairChart g hd hF).trans (by rw [integral_indicator hS])

theorem endpoint_mem (hD : 30 ≤ D) {u : DiskPlane} (h : 8000*‖u‖^2 ≤ D)
    {a : ℝ} {i : Fin 3} (hpair : (i = 1 ∧ a = -D/4) ∨ (i = 2 ∧ a = D/4))
    {t : ℝ} (ht : t ∈ Ioc a (a+1)) :
    pairChart g (u,t) ∈ Metric.ball (g.position i) (3*D/10) := by
  have hd : 0 < D := by linarith
  have aux {s r : ℝ} (hu : s ≤ D/4+1) (hp : 0 ≤ s)
      (he : r^2 = s^2+D*‖u‖^2) : r < 3*D/10 := by
    nlinarith [mul_le_mul_of_nonneg_left h hd.le, mul_le_mul_of_nonneg_right hD hd.le]
  rw [Metric.mem_ball]
  obtain ⟨ha,hb⟩ := ht
  rcases hpair with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact aux (by dsimp;linarith) (by dsimp;linarith) (pair_dist_one g hd.le (u,t))
  · exact aux (by dsimp;linarith) (by dsimp;linarith) (pair_dist_two g hd.le (u,t))

end MolecularGround.Fractional.Trimer
