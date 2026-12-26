module
public import MolecularGround.Analysis.ContinuumMomentPhysicalReduced
open MeasureTheory Set Filter
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPolarPoint_measurableEmbedding : MeasurableEmbedding continuumPolarPoint := by
  exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:R3)).compl).comp
    (homeomorphUnitSphereProd R3).symm.measurableEmbedding

theorem continuumPolarPoint_measurePreserving :
    MeasurePreserving continuumPolarPoint continuumPolarMeasure (volume:Measure R3) := by
  let e := (homeomorphUnitSphereProd R3).toMeasurableEquiv
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:R3)).compl
  have hm' : MeasurePreserving (Subtype.val : ↑({0}ᶜ:Set R3) → R3)
      (Measure.comap Subtype.val volume) (volume.restrict ({0}ᶜ:Set R3)) := by
    refine ⟨hm.measurable,?_⟩
    rw [hm.map_comap]
    congr 1
    exact Subtype.range_val
  have hmp : MeasurePreserving continuumPolarPoint continuumPolarMeasure (volume.restrict ({0}ᶜ:Set R3)) :=
    hm'.comp (MeasurePreserving.symm e continuumPolar_measurePreserving)
  have hrestrict : (volume : Measure R3).restrict ({0}ᶜ:Set R3) = volume := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simp
  rwa [hrestrict] at hmp

def continuumPhysicalPolarExtend (f : ContinuumPolar → ℂ) : R3 → ℂ :=
  Function.extend continuumPolarPoint f (fun _=>0)

theorem continuumPhysicalPolarExtend_measurable (f : ContinuumPolar→ℂ) (hf : Measurable f) :
    Measurable (continuumPhysicalPolarExtend f) :=
  continuumPolarPoint_measurableEmbedding.measurable_extend hf measurable_const

theorem continuumPhysicalPolarExtend_apply (f : ContinuumPolar→ℂ) (p : ContinuumPolar) :
    continuumPhysicalPolarExtend f (continuumPolarPoint p)=f p := by
  exact continuumPolarPoint_measurableEmbedding.injective.extend_apply f _ p

theorem continuumPhysicalPolarExtend_memLp (f : ContinuumPolar→ℂ) (hf : Measurable f)
    (hL : MemLp f 2 continuumPolarMeasure) : MemLp (continuumPhysicalPolarExtend f) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (continuumPhysicalPolarExtend_measurable f hf).aestronglyMeasurable).2
  apply (continuumPolarPoint_measurePreserving.integrable_comp_emb continuumPolarPoint_measurableEmbedding).1
  apply (hL.integrable_norm_pow two_ne_zero).congr
  exact Filter.Eventually.of_forall fun p=>by simp [Function.comp_def,continuumPhysicalPolarExtend_apply]

theorem continuumReducedPolar_divRadius_memLp (f : ContinuumPolar→ℂ) (hf : Measurable f)
    (hL : MemLp f 2 continuumReducedPolarMeasure) :
    MemLp (fun p : ContinuumPolar => f p/((p.2:ℝ):ℂ)) 2 continuumPolarMeasure := by
  have hm : AEStronglyMeasurable (fun p : ContinuumPolar => f p/((p.2:ℝ):ℂ)) continuumPolarMeasure :=
    (hf.div (Complex.continuous_ofReal.measurable.comp (measurable_subtype_coe.comp measurable_snd))).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  rw [continuumPolarMeasure_density]
  let d := fun p : ContinuumPolar=>ENNReal.ofReal ((p.2:ℝ)^2)
  have hd : Measurable d := ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).2
  apply (hL.integrable_norm_pow two_ne_zero).congr
  filter_upwards with p
  have hp := p.2.property
  change ‖f p‖^2=(d p).toReal • ‖f p/((p.2:ℝ):ℂ)‖^2
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
  unfold d
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  field_simp [hp.ne']

end MolecularGround
