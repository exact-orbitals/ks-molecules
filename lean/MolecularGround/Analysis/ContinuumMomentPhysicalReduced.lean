module
public import MolecularGround.Analysis.ContinuumMomentAngularEquality
public import MolecularGround.Analysis.ContinuumRadialIntegrability
open MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumMomentPhysicalReduced (u : R3→ℂ) (p : ContinuumSphere×ℝ) : ℂ :=
  (p.2:ℂ)*u (p.2 • (p.1:R3))

theorem continuumMomentPhysicalReduced_measurable (u : R3→ℂ) (hu : Measurable u) :
    Measurable (continuumMomentPhysicalReduced u) := by
  unfold continuumMomentPhysicalReduced
  exact (Complex.continuous_ofReal.measurable.comp measurable_snd).mul
    (hu.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))

theorem continuumMomentPhysicalReduced_memLp (u : R3→ℂ) (hum : Measurable u) (hu : MemLp u 2 volume)
    (R : ℝ) (hR : 0≤R) :
    MemLp (continuumMomentPhysicalReduced u) 2 (continuumSphereMeasure.prod (volume.restrict (Ioi R))) := by
  have h := continuum_integrable_polar_reduced (fun x=>‖u x‖^2) (hu.integrable_norm_pow two_ne_zero)
  let g := fun p : ContinuumSphere×ℝ=>‖continuumMomentPhysicalReduced u p‖^2
  let e := Prod.map (id : ContinuumSphere → ContinuumSphere) (Subtype.val : ContinuumRadius→ℝ)
  have hG : Integrable (g ∘ e) continuumReducedPolarMeasure := by
    apply h.congr
    filter_upwards with p
    unfold g e continuumMomentPhysicalReduced
    change _=‖((p.2:ℝ):ℂ)*u ((p.2:ℝ) • (p.1:R3))‖^2
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.2.property.le,mul_pow]
  have hG' := (continuumPolarRealRadius_embedding.integrable_map_iff).2 hG
  rw [continuumPolarRealRadius_measurePreserving.map_eq] at hG'
  have hm : AEStronglyMeasurable (continuumMomentPhysicalReduced u) (continuumSphereMeasure.prod (volume.restrict (Ioi 0))) := (continuumMomentPhysicalReduced_measurable u hum).aestronglyMeasurable
  have hLp := (memLp_two_iff_integrable_sq_norm hm).2 hG'
  exact hLp.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioi_subset_Ioi hR) le_rfl))

theorem continuumMomentPhysicalWeighted_memLp (u : R3→ℂ) (hum : Measurable u) (hu : MemLp u 2 volume)
    (R : ℝ) (hR : 0≤R) (qSlope : ℝ→ℂ) (hqm : Measurable qSlope)
    (C : ℝ) (_hC : 0≤C) (hB : ∀ r,‖qSlope r‖≤C) :
    MemLp (fun p : ContinuumSphere×ℝ=>qSlope p.2*continuumMomentPhysicalReduced u p) 2
      (continuumSphereMeasure.prod (volume.restrict (Ioi R))) := by
  have h := continuumMomentPhysicalReduced_memLp u hum hu R hR
  have h' := h.norm.const_mul C
  apply h'.mono' ((hqm.comp measurable_snd).mul (continuumMomentPhysicalReduced_measurable u hum)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p=>by
    change ‖qSlope p.2*continuumMomentPhysicalReduced u p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB p.2) (norm_nonneg _)

end MolecularGround
