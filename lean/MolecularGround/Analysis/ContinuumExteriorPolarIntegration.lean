module
public import MolecularGround.Analysis.ContinuumPhysicalPolarExtension
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

def continuumExteriorSet (R : ℝ) : Set R3 := {x | R<‖x‖}

theorem continuumExteriorSet_measurable (R : ℝ) : MeasurableSet (continuumExteriorSet R) :=
  measurableSet_lt measurable_const continuous_norm.measurable

def continuumExteriorPolarFn (f : R3→ℂ) (p : ContinuumSphere×ℝ) : ℂ :=
  (p.2:ℂ)^2*f (p.2 • (p.1:R3))

theorem continuumPolarPoint_norm (p : ContinuumPolar) : ‖continuumPolarPoint p‖=(p.2:ℝ) := by
  rw [continuumPolarPoint_smul,norm_smul,Real.norm_of_nonneg p.2.property.le]
  have hd : ‖(p.1:R3)‖=1 := by simpa [mem_sphere,dist_zero_right] using p.1.property
  rw [hd,mul_one]

theorem continuumExteriorPolar_integrable_iff (f : R3→ℂ) (R : ℝ) (hR : 0≤R) :
    IntegrableOn f (continuumExteriorSet R) ↔
      Integrable (continuumExteriorPolarFn f) (continuumSphereMeasure.prod (volume.restrict (Ioi R))) := by
  let g := (continuumExteriorSet R).indicator f
  rw [←integrable_indicator_iff (continuumExteriorSet_measurable R)]
  change Integrable g volume ↔ _
  rw [←continuumPolarPoint_measurePreserving.integrable_comp_emb continuumPolarPoint_measurableEmbedding]
  rw [continuumPolarMeasure_density]
  let D := fun p : ContinuumPolar=>ENNReal.ofReal ((p.2:ℝ)^2)
  have hd : Measurable D := ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  let G : ContinuumSphere×ℝ→ℂ := (univ×ˢIoi R).indicator (continuumExteriorPolarFn f)
  have he : (fun p : ContinuumPolar=>(D p).toReal • (g ∘ continuumPolarPoint) p)=
      G ∘ Prod.map id (Subtype.val : ContinuumRadius → ℝ) := by
    funext p
    have hn := continuumPolarPoint_norm p
    unfold g G D continuumExteriorPolarFn
    rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul]
    change (((p.2:ℝ)^2:ℝ):ℂ)*(continuumExteriorSet R).indicator f (continuumPolarPoint p)=
      (univ×ˢIoi R).indicator (fun p : ContinuumSphere×ℝ=>(p.2:ℂ)^2*f (p.2 • (p.1:R3))) (p.1,(p.2:ℝ))
    by_cases hp : R<(p.2:ℝ)
    · have hx : continuumPolarPoint p∈continuumExteriorSet R := by change R<‖continuumPolarPoint p‖; rwa [hn]
      rw [indicator_of_mem hx,indicator_of_mem (show (p.1,(p.2:ℝ))∈univ×ˢIoi R from ⟨mem_univ _,hp⟩),continuumPolarPoint_smul]
      push_cast
      rfl
    · have hx : continuumPolarPoint p∉continuumExteriorSet R := by intro h; apply hp; change R<‖continuumPolarPoint p‖ at h; rwa [hn] at h
      rw [indicator_of_notMem hx,indicator_of_notMem (show (p.1,(p.2:ℝ))∉univ×ˢIoi R from fun h=>hp h.2),mul_zero]
  rw [he,←continuumPolarRealRadius_embedding.integrable_map_iff,continuumPolarRealRadius_measurePreserving.map_eq]
  unfold G
  rw [integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioi)]
  unfold IntegrableOn
  rw [←Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hR)]

theorem continuumExteriorPolar_integral (f : R3→ℂ) (R : ℝ) (hR : 0≤R) :
    (∫ x in continuumExteriorSet R,f x)=
      ∫ p,continuumExteriorPolarFn f p ∂continuumSphereMeasure.prod (volume.restrict (Ioi R)) := by
  rw [←integral_indicator (continuumExteriorSet_measurable R),continuum_integral_polar,continuumPolarMeasure_density]
  let D := fun p : ContinuumPolar=>ENNReal.ofReal ((p.2:ℝ)^2)
  have hd : Measurable D := ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  let G : ContinuumSphere×ℝ→ℂ := (univ×ˢIoi R).indicator (continuumExteriorPolarFn f)
  have he : ∀ p : ContinuumPolar,(D p).toReal • (continuumExteriorSet R).indicator f (continuumPolarPoint p)=
      G (p.1,(p.2:ℝ)) := by
    intro p
    have hn := continuumPolarPoint_norm p
    unfold G D continuumExteriorPolarFn
    rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul]
    by_cases hp : R<(p.2:ℝ)
    · have hx : continuumPolarPoint p∈continuumExteriorSet R := by change R<‖continuumPolarPoint p‖; rwa [hn]
      rw [indicator_of_mem hx,indicator_of_mem (show (p.1,(p.2:ℝ))∈univ×ˢIoi R from ⟨mem_univ _,hp⟩),continuumPolarPoint_smul]
      push_cast
      rfl
    · have hx : continuumPolarPoint p∉continuumExteriorSet R := by intro h; apply hp; change R<‖continuumPolarPoint p‖ at h; rwa [hn] at h
      rw [indicator_of_notMem hx,indicator_of_notMem (show (p.1,(p.2:ℝ))∉univ×ˢIoi R from fun h=>hp h.2),mul_zero]
  simp_rw [he]
  rw [show (∫ p : ContinuumPolar,G (p.1,(p.2:ℝ)) ∂continuumReducedPolarMeasure)=
      ∫ p,G p ∂continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ))) from 
        continuumPolarRealRadius_measurePreserving.integral_comp continuumPolarRealRadius_embedding G]
  unfold G
  rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioi)]
  rw [←Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hR)]

end MolecularGround
