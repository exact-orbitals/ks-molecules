module
public import MolecularGround.Analysis.ContinuumPhysicalEigenClassical
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuum_integrable_polar_reduced (F : R3 → ℝ) (hF : Integrable F volume) :
    Integrable (fun p : ContinuumPolar => (p.2:ℝ)^2 * F ((p.2:ℝ) • (p.1:R3))) continuumReducedPolarMeasure := by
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
  have h := hmp.integrable_comp_of_integrable (hF.restrict (s:=({0}ᶜ:Set R3)))
  change Integrable (fun p=>F (continuumPolarPoint p)) continuumPolarMeasure at h
  rw [continuumPolarMeasure_density] at h
  let d := fun p : ContinuumPolar => ENNReal.ofReal ((p.2:ℝ)^2)
  have hd : Measurable d := ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  have hdtop : ∀ᵐ p ∂continuumReducedPolarMeasure,d p<⊤ := Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  have h' := (integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable hdtop).1 h
  apply h'.congr
  filter_upwards [] with p
  change (d p).toReal • F (continuumPolarPoint p) = _
  rw [continuumPolarPoint_smul]
  unfold d
  simp [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

theorem continuum_integrable_radial_integral (F : R3 → ℝ) (hF : Integrable F volume) (R : ℝ) (hR : 0≤R) :
    IntegrableOn (fun r : ℝ=>∫ dir : ContinuumSphere,r^2*F (r • (dir:R3)) ∂continuumSphereMeasure) (Ioi R) := by
  let ν := Measure.comap (Subtype.val : ContinuumRadius → ℝ) volume
  have h := continuum_integrable_polar_reduced F hF
  change Integrable _ (continuumSphereMeasure.prod ν) at h
  have h' := h.integral_prod_right
  have hme := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a:=(0:ℝ)))
  have hmap : Measure.map (Subtype.val : ContinuumRadius → ℝ) ν = volume.restrict (Ioi (0:ℝ)) := by
    unfold ν
    rw [hme.map_comap]
    congr 1
    exact Subtype.range_val
  have h'' : IntegrableOn (fun r : ℝ=>∫ dir : ContinuumSphere,r^2*F (r • (dir:R3)) ∂continuumSphereMeasure) (Ioi (0:ℝ)) := by
    unfold IntegrableOn
    rw [←hmap,hme.integrable_map_iff]
    exact h'
  exact h''.mono_set (Ioi_subset_Ioi hR)

theorem continuumRadialFluxMass_integrable (u : R3 → ℂ) (hu : MemLp u 2 volume) (V : R3 → ℝ) (R : ℝ) (hR : 0≤R) :
    IntegrableOn (continuumPhysicalRadialFluxData u V).A (Ioi R) := by
  have h := continuum_integrable_radial_integral (fun x=>‖u x‖^2) (hu.integrable_norm_pow two_ne_zero) R hR
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  change (∫ dir : ContinuumSphere,r^2*‖u (r • (dir:R3))‖^2 ∂continuumSphereMeasure) = continuumSpherePair (continuumEigenRadialValue u r) (continuumEigenRadialValue u r)
  rw [continuumSpherePair_self]
  apply integral_congr_ae
  filter_upwards [] with dir
  unfold continuumEigenRadialValue
  rw [norm_smul,Real.norm_of_nonneg (hR.trans hr.le),mul_pow]

end MolecularGround
