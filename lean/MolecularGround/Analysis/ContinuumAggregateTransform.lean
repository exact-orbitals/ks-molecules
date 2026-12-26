module

public import MolecularGround.Analysis.ContinuumAggregateMeasure

/-! Aggregate Stieltjes transforms are computed purely on nonnegative energies
when their negative restrictions cancel. This is an exact integral identity for
the original finite-family resolvent pairing, not a termwise zero assumption. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

theorem continuumPhysicalKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (z : ℂ) (hz : z.im ≠ 0) : Integrable (continuumPhysicalKernel z) μ :=
  Integrable.of_bound (continuumPhysicalKernel_continuous z hz).aestronglyMeasurable
    |z.im|⁻¹ (Eventually.of_forall (continuumPhysicalKernel_norm_le z hz))

theorem continuum_measure_sum_restrict {M : ℕ} (μ : Fin M → Measure ℝ)
    (s : Set ℝ) : (∑ i, μ i).restrict s = ∑ i, (μ i).restrict s := by
  apply Measure.ext
  intro t ht
  rw [Measure.restrict_apply ht,Measure.finsetSum_apply,Measure.finsetSum_apply]
  exact Finset.sum_congr rfl (fun i hi => (Measure.restrict_apply ht).symm)

theorem continuum_integral_difference_nonnegative {M : ℕ} (μ ν : Fin M → Measure ℝ)
    (z : ℂ) (hz : z.im ≠ 0)
    (hμ : ∀ i, IsFiniteMeasure (μ i)) (hν : ∀ i, IsFiniteMeasure (ν i))
    (hneg : (∑ i, μ i).restrict (Iio 0) = (∑ i, ν i).restrict (Iio 0)) :
    (∑ i, ∫ x, continuumPhysicalKernel z x ∂μ i) -
      (∑ i, ∫ x, continuumPhysicalKernel z x ∂ν i) =
    (∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂μ i) -
      (∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂ν i) := by
  have hμint (i : Fin M) : Integrable (continuumPhysicalKernel z) (μ i) :=
    @continuumPhysicalKernel_integrable (μ i) (hμ i) z hz
  have hνint (i : Fin M) : Integrable (continuumPhysicalKernel z) (ν i) :=
    @continuumPhysicalKernel_integrable (ν i) (hν i) z hz
  have hneg' := congrArg (fun m : Measure ℝ => ∫ x, continuumPhysicalKernel z x ∂m) hneg
  rw [continuum_measure_sum_restrict,continuum_measure_sum_restrict,
      integral_finsetSum_measure (fun i hi => (hμint i).restrict),
      integral_finsetSum_measure (fun i hi => (hνint i).restrict)] at hneg'
  have hμsplit (i : Fin M) := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) (hμint i)
  have hνsplit (i : Fin M) := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) (hνint i)
  have hμsplit' (i : Fin M) :
      (∫ x, continuumPhysicalKernel z x ∂μ i) =
      (∫ x in Iio 0, continuumPhysicalKernel z x ∂μ i) +
      (∫ x in Ici 0, continuumPhysicalKernel z x ∂μ i) := by
    simpa only [compl_Iio] using (hμsplit i).symm
  have hνsplit' (i : Fin M) :
      (∫ x, continuumPhysicalKernel z x ∂ν i) =
      (∫ x in Iio 0, continuumPhysicalKernel z x ∂ν i) +
      (∫ x in Ici 0, continuumPhysicalKernel z x ∂ν i) := by
    simpa only [compl_Iio] using (hνsplit i).symm
  simp_rw [hμsplit',hνsplit',Finset.sum_add_distrib]
  rw [hneg']
  abel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuum_aggregate_resolvent_on_nonnegative (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (hinj : Function.Injective B) (c : ℝ) {M : ℕ} (g f : Fin M → H)
    (z : ℂ) (hz : z.im ≠ 0)
    (hneg : (∑ i, continuumEnergyMeasure B hB c (g i + f i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hB c (g i - f i)).restrict (Iio 0))
    (hnegi : (∑ i, continuumEnergyMeasure B hB c (g i + Complex.I • f i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hB c (g i - Complex.I • f i)).restrict (Iio 0)) :
    continuumPairing g f (continuumBoundedResolvent B hB ((c:ℂ)+z) (by simpa using hz)) =
      ((∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g i+f i)) -
        (∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g i-f i))) / 4 -
      Complex.I * ((∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g i+Complex.I • f i)) -
        (∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g i-Complex.I • f i))) / 4 := by
  unfold continuumPairing
  simp_rw [continuumEnergyMeasure_resolvent_cross B hB hinj c _ _ z hz]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
      continuum_integral_difference_nonnegative _ _ z hz
        (fun i => continuumEnergyMeasure_finite _ _ _ _) (fun i => continuumEnergyMeasure_finite _ _ _ _) hneg,
      continuum_integral_difference_nonnegative _ _ z hz
        (fun i => continuumEnergyMeasure_finite _ _ _ _) (fun i => continuumEnergyMeasure_finite _ _ _ _) hnegi]

end MolecularGround
