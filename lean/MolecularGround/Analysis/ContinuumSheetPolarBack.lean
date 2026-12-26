module
public import MolecularGround.Analysis.ContinuumSheetBallFamily
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLens_ae_cartesian_restrict (P : R3→Prop) (D : Set ℝ) (hD : MeasurableSet D)
    (hPos : D ⊆ Ioi 0)
    (hMeas : MeasurableSet {p : ContinuumSphere × ℝ | P (p.2 • (p.1:R3))})
    (hP : ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict D, P (r • (w:R3))) :
    ∀ᵐ x : R3, ‖x‖∈D → P x := by
  have hProd := (Measure.ae_prod_iff_ae_ae hMeas).2 hP
  have he : (continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ)))).restrict (univ×ˢD)=
      continuumSphereMeasure.prod (volume.restrict D) := by
    rw [←Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict hD,inter_eq_left.mpr hPos]
  rw [←he,ae_restrict_iff' (MeasurableSet.univ.prod hD)] at hProd
  have hProd' : ∀ᵐ p : ContinuumSphere × ℝ ∂continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ))),
      p.2∈D→P (p.2 • (p.1:R3)) := by
    filter_upwards [hProd] with p hp hpD
    exact hp ⟨mem_univ _,hpD⟩
  rw [←continuumPolarRealRadius_measurePreserving.map_eq,continuumPolarRealRadius_embedding.ae_map_iff] at hProd'
  have hRed : ∀ᵐ p : ContinuumPolar ∂continuumReducedPolarMeasure,
      ‖continuumPolarPoint p‖∈D→P (continuumPolarPoint p) := by
    filter_upwards [hProd'] with p hp
    rw [continuumLens_polarPoint_norm,continuumPolarPoint_smul]
    exact hp
  have hAC : continuumPolarMeasure ≪ continuumReducedPolarMeasure := by
    rw [continuumPolarMeasure_density]
    exact withDensity_absolutelyContinuous _ _
  have hFin := (continuumPolarPoint_measurableEmbedding.ae_map_iff (μ:=continuumPolarMeasure)
    (p:=fun x : R3=>‖x‖∈D→P x)).2 (hRed.filter_mono hAC.ae_le)
  rw [continuumPolarPoint_measurePreserving.map_eq] at hFin
  exact hFin

end MolecularGround
