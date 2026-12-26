module
public import MolecularGround.Analysis.ContinuumAnnulusUniformJoint
public import MolecularGround.Analysis.ContinuumPhysicalPolarExtension
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLensTrace_ae (u v : R3→ℂ) (lo hi s t ε : ℝ)
    (hs : 0<s) (hε : 0<ε) (hlo : lo<s) (hhi : t<hi)
    (hLocal : ∀ y∈continuumAnnulus lo hi, ∀ᵐ x, x∈ball y (ε*‖y‖) → u x=v x) :
    ∀ᵐ x : R3, ‖x‖∈Icc s t → u x=v x := by
  let A := closedBall (0:R3) t ∩ (ball 0 s)ᶜ
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have hAs : ∀ x∈A, ‖x‖∈Icc s t := by
    intro x hx
    exact ⟨le_of_not_gt (by simpa [A,dist_zero_right] using hx.2),by simpa [dist_zero_right] using hx.1⟩
  have hSub : A ⊆ continuumAnnulus lo hi := fun x hx=>⟨hlo.trans_le (hAs x hx).1,(hAs x hx).2.trans_lt hhi⟩
  let U := fun y : A=>ball (y:R3) (ε*‖(y:R3)‖)
  have hCover : A ⊆ ⋃ y,U y := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (mul_pos hε (hs.trans_le (hAs x hx).1))⟩
  obtain ⟨I,hI⟩ := hA.elim_finite_subcover U (fun _=>isOpen_ball) hCover
  have hAll : ∀ᵐ x : R3, ∀ y∈I,x∈U y → u x=v x :=
    (I.eventually_all).2 (fun y _=>hLocal y (hSub y.property))
  filter_upwards [hAll] with x hx hxI
  have hxA : x∈A := ⟨by simpa [dist_zero_right] using hxI.2,
    by simpa [dist_zero_right,not_lt] using hxI.1⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hI hxA)
  obtain ⟨hyI,hyU⟩ := mem_iUnion.mp hy
  exact hx y hyI hyU

theorem continuumLens_ae_polar (P : R3→Prop) (hP : ∀ᵐ x, P x) :
    ∀ᵐ p : ContinuumSphere × ℝ ∂continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ))),
      P (p.2 • (p.1:R3)) := by
  let d := fun p : ContinuumPolar=>ENNReal.ofReal ((p.2:ℝ)^2)
  have hd : Measurable d := ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  have h := (continuumPolarPoint_measurableEmbedding.ae_map_iff (μ:=continuumPolarMeasure)
    (p:=P)).mp (continuumPolarPoint_measurePreserving.map_eq.symm ▸ hP)
  rw [continuumPolarMeasure_density,ae_withDensity_iff hd] at h
  have h' : ∀ᵐ p : ContinuumPolar ∂continuumReducedPolarMeasure,P (continuumPolarPoint p) := by
    filter_upwards [h] with p hp
    exact hp (by unfold d; exact ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos p.2.property)))
  rw [←continuumPolarRealRadius_measurePreserving.map_eq,continuumPolarRealRadius_embedding.ae_map_iff]
  simpa [continuumPolarPoint_smul] using h'

theorem continuumLens_ae_polar_restrict (P : R3→Prop) (hP : ∀ᵐ x, P x)
    (D : Set ℝ) (hD : D ⊆ Ioi 0) (hPm : MeasurableSet {p : ContinuumSphere × ℝ | P (p.2 • (p.1:R3))}) :
    ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict D,P (r • (w:R3)) := by
  apply (Measure.ae_prod_iff_ae_ae hPm).1
  exact (continuumLens_ae_polar P hP).filter_mono (ae_mono (Measure.prod_mono le_rfl (Measure.restrict_mono hD le_rfl)))

end MolecularGround
