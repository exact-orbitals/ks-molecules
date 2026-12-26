module
public import MolecularGround.MainDefinitions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Polar coordinates in any dimension
-/

open MeasureTheory Set Metric
@[expose] public noncomputable section
namespace MolecularGround
variable (ι : Type*) [Fintype ι]

abbrev ScalarSphere := ↑(sphere (0:EuclideanSpace ℝ ι) 1)
abbrev ScalarRadius := ↑(Ioi (0:ℝ))
abbrev ScalarPolar := ScalarSphere ι × ScalarRadius

def scalarSphereMeasure : Measure (ScalarSphere ι) :=
  (volume : Measure (EuclideanSpace ℝ ι)).toSphere

def scalarPolarMeasure : Measure (ScalarPolar ι) :=
  (scalarSphereMeasure ι).prod (Measure.volumeIoiPow (Fintype.card ι - 1))

def scalarPolarPoint (p : ScalarPolar ι) : EuclideanSpace ℝ ι :=
  (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)).symm p

theorem scalarPolar_measurePreserving :
    MeasurePreserving (homeomorphUnitSphereProd (EuclideanSpace ℝ ι))
      (Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ ι))) (scalarPolarMeasure ι) := by
  have hf : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := by simp
  have h := (volume : Measure (EuclideanSpace ℝ ι)).measurePreserving_homeomorphUnitSphereProd
  rw [hf] at h
  exact h

theorem scalarPolarPoint_smul (p : ScalarPolar ι) :
    scalarPolarPoint ι p = (p.2:ℝ) • (p.1:EuclideanSpace ℝ ι) := rfl

/-- An integral over the space in polar coordinates. -/
theorem scalar_integral_polar [Nonempty ι] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : EuclideanSpace ℝ ι → G) :
    (∫ x, f x) = ∫ p, f (scalarPolarPoint ι p) ∂scalarPolarMeasure ι := by
  have hrestrict : (volume : Measure (EuclideanSpace ℝ ι)).restrict ({0}ᶜ : Set (EuclideanSpace ℝ ι)) = volume := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simp
  calc
    (∫ x, f x) = ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ ι)), f x := by rw [hrestrict]
    _ = ∫ x : ↑({0}ᶜ : Set (EuclideanSpace ℝ ι)), f x ∂Measure.comap Subtype.val
      (volume : Measure (EuclideanSpace ℝ ι)) :=
      (integral_subtype_comap (measurableSet_singleton _).compl f).symm
    _ = ∫ p, f (scalarPolarPoint ι p) ∂scalarPolarMeasure ι := by
      have h := (scalarPolar_measurePreserving ι).integral_comp
        (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)).measurableEmbedding
        (fun p => f (scalarPolarPoint ι p))
      simpa [scalarPolarPoint] using h

end MolecularGround

namespace MolecularGround
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The integral of a function of the radius times a function of the direction is a product. -/
lemma scalar_homogeneous_annulus_integral
    (f : EuclideanSpace ℝ ι → ℝ) (w : ℝ → ℝ)
    (hf : ∀ t > (0:ℝ), ∀ x, f (t • x) = f x) :
    (∫ x, w ‖x‖ * f x) =
      (∫ ω : ScalarSphere ι, f (ω:EuclideanSpace ℝ ι) ∂scalarSphereMeasure ι) *
      (∫ r : ScalarRadius, w (r:ℝ) ∂Measure.volumeIoiPow (Fintype.card ι-1)) := by
  rw [scalar_integral_polar ι]
  have he : (fun p : ScalarPolar ι => w ‖scalarPolarPoint ι p‖ * f (scalarPolarPoint ι p)) =
      fun p => f (p.1:EuclideanSpace ℝ ι) * w (p.2:ℝ) := by
    funext p
    rw [scalarPolarPoint_smul,hf (p.2:ℝ) p.2.property, norm_smul,
      Real.norm_of_nonneg p.2.property.le]
    have hω : ‖(p.1:EuclideanSpace ℝ ι)‖ = 1 := by
      simpa [mem_sphere,dist_zero_right] using p.1.property
    rw [hω,mul_one,mul_comm]
  rw [he]
  unfold scalarPolarMeasure scalarSphereMeasure
  exact integral_prod_mul (fun ω : ScalarSphere ι => f (ω:EuclideanSpace ℝ ι)) (fun r : ScalarRadius => w (r:ℝ))

end MolecularGround
