module

public import MolecularGround.MainDefinitions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact polar coordinate measure for the physical R3 molecule. Uses
Mathlib's Haar-to-sphere measure-preserving chart and removes the origin
only as a null set. This is the first physical weak-form bridge, rather
than an assumed radial measure. -/

open MeasureTheory Set Metric

@[expose] public noncomputable section

namespace MolecularGround

abbrev ContinuumSphere := ↑(sphere (0:R3) 1)
abbrev ContinuumRadius := ↑(Ioi (0:ℝ))
abbrev ContinuumPolar := ContinuumSphere × ContinuumRadius

def continuumSphereMeasure : Measure ContinuumSphere := (volume : Measure R3).toSphere

instance : IsFiniteMeasure continuumSphereMeasure := by
  unfold continuumSphereMeasure
  infer_instance

instance : SigmaFinite (Measure.comap (Subtype.val : ContinuumRadius → ℝ) volume) := by
  have h0 : Measure.volumeIoiPow 0 = Measure.comap (Subtype.val : ContinuumRadius → ℝ) volume := by
    simp [Measure.volumeIoiPow]
  exact h0 ▸ inferInstanceAs (SigmaFinite (Measure.volumeIoiPow 0))

def continuumPolarMeasure : Measure ContinuumPolar :=
  continuumSphereMeasure.prod (Measure.volumeIoiPow 2)

def continuumPolarPoint (p : ContinuumPolar) : R3 :=
  (homeomorphUnitSphereProd R3).symm p

/-- The true physical polar chart is measure preserving with density r². -/
theorem continuumPolar_measurePreserving :
    MeasurePreserving (homeomorphUnitSphereProd R3)
      (Measure.comap Subtype.val (volume : Measure R3)) continuumPolarMeasure := by
  have hf : Module.finrank ℝ R3 = 3 := by simp [R3]
  have h := (volume : Measure R3).measurePreserving_homeomorphUnitSphereProd
  rw [hf] at h
  exact h

theorem continuumPolarPoint_smul (p : ContinuumPolar) :
    continuumPolarPoint p = (p.2:ℝ) • (p.1:R3) := by
  rfl

/-- Exact Bochner integral change of coordinates using the radial measure r²dr.
The omitted origin has zero physical Lebesgue measure. -/
theorem continuum_integral_polar {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : R3 → G) :
    (∫ x, f x) = ∫ p, f (continuumPolarPoint p) ∂continuumPolarMeasure := by
  have hrestrict : (volume : Measure R3).restrict ({0}ᶜ : Set R3) = volume := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simp
  calc
    (∫ x, f x) = ∫ x in ({0}ᶜ : Set R3), f x := by rw [hrestrict]
    _ = ∫ x : ↑({0}ᶜ : Set R3), f x ∂Measure.comap Subtype.val (volume : Measure R3) :=
      (integral_subtype_comap (measurableSet_singleton _).compl f).symm
    _ = ∫ p, f (continuumPolarPoint p) ∂continuumPolarMeasure := by
      have h := continuumPolar_measurePreserving.integral_comp
        (homeomorphUnitSphereProd R3).measurableEmbedding (fun p => f (continuumPolarPoint p))
      simpa [continuumPolarPoint] using h

/-- The reduced radial measure dω dr, with no r² weight. -/
def continuumReducedPolarMeasure : Measure ContinuumPolar :=
  continuumSphereMeasure.prod (Measure.comap Subtype.val (volume : Measure ℝ))

theorem continuumPolarMeasure_density :
    continuumPolarMeasure = continuumReducedPolarMeasure.withDensity
      (fun p => ENNReal.ofReal ((p.2:ℝ)^2)) := by
  unfold continuumPolarMeasure continuumReducedPolarMeasure Measure.volumeIoiPow
  exact prod_withDensity_right (measurable_subtype_coe.pow_const 2).ennreal_ofReal

theorem continuumPolarRealRadius_embedding :
    MeasurableEmbedding (Prod.map (id : ContinuumSphere → ContinuumSphere) (Subtype.val : ContinuumRadius → ℝ)) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

/-- The radius as a real number instead of a positive one. -/
theorem continuumPolarRealRadius_measurePreserving :
    MeasurePreserving (Prod.map (id : ContinuumSphere → ContinuumSphere) (Subtype.val : ContinuumRadius → ℝ))
      continuumReducedPolarMeasure (continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ)))) :=
  (MeasurePreserving.id _).prod ⟨measurable_subtype_coe,by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap,Subtype.range_val]⟩

end MolecularGround
