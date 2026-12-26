module
public import MolecularGround.Analysis.ContinuumMomentPhysicalPairing
open MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentPhysical_ae_eq_shared
    (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁)
    (u₀ u₁ : Lp ℂ 2 (volume:Measure R3)) (R : ℝ) (hR : 0<R)
    (hθ : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (d₀ d₁ : ℝ→ℂ) (hd₀ : Measurable d₀) (hd₁ : Measurable d₁)
    (C₀ C₁ : ℝ) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hB₀ : ∀ r,‖d₀ r‖≤C₀) (hB₁ : ∀ r,‖d₁ r‖≤C₁)
    (hdShare : ∀ᵐ r : ℝ ∂volume.restrict (Ioi R),continuumMomentRay θ₀ r=continuumMomentRay θ₁ r → d₀ r=d₁ r ∧ d₀ r≠0)
    (hMom : ∀ m : ℕ,0 < m → ∀ S : Set ContinuumSphere, MeasurableSet S →
      (∫ p in S×ˢ(univ:Set ℝ),d₀ p.2*continuumMomentPhysicalReduced u₀ p/(continuumMomentRay θ₀ p.2)^m
        ∂continuumSphereMeasure.prod (volume.restrict (Ioi R))) =
      (∫ p in S×ˢ(univ:Set ℝ),d₁ p.2*continuumMomentPhysicalReduced u₁ p/(continuumMomentRay θ₁ p.2)^m
        ∂continuumSphereMeasure.prod (volume.restrict (Ioi R)))) :
    ∀ᵐ p ∂continuumSphereMeasure.prod (volume.restrict (Ioi R)),
      continuumMomentRay θ₀ p.2=continuumMomentRay θ₁ p.2 →
      u₀ (p.2 • (p.1:R3))=u₁ (p.2 • (p.1:R3)) := by
  have hW₀ := continuumMomentPhysicalWeighted_memLp u₀ (Lp.stronglyMeasurable u₀).measurable (Lp.memLp u₀) R hR.le d₀ hd₀ C₀ hC₀ hB₀
  have hW₁ := continuumMomentPhysicalWeighted_memLp u₁ (Lp.stronglyMeasurable u₁).measurable (Lp.memLp u₁) R hR.le d₁ hd₁ C₁ hC₁ hB₁
  have hEq := continuumMomentAngular_ae_eq_shared continuumSphereMeasure θ₀ θ₁ hθ₀ hθ₁
      (fun p=>d₀ p.2*continuumMomentPhysicalReduced u₀ p)
      (fun p=>d₁ p.2*continuumMomentPhysicalReduced u₁ p) R hR hθ hW₀ hW₁ hMom
  have hMeas : MeasurableSet {p : ContinuumSphere×ℝ | continuumMomentRay θ₀ p.2=continuumMomentRay θ₁ p.2 →
      u₀ (p.2 • (p.1:R3))=u₁ (p.2 • (p.1:R3))} := by
    apply MeasurableSet.imp
    · exact measurableSet_eq_fun ((continuumMomentRay_continuous θ₀ hθ₀).measurable.comp measurable_snd)
        ((continuumMomentRay_continuous θ₁ hθ₁).measurable.comp measurable_snd)
    · exact measurableSet_eq_fun
        ((Lp.stronglyMeasurable u₀).measurable.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
        ((Lp.stronglyMeasurable u₁).measurable.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
  apply (Measure.ae_prod_iff_ae_ae hMeas).2
  filter_upwards [hEq] with a ha
  filter_upwards [ha,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=R)),hdShare] with r hr hRr hDS hShare
  obtain ⟨hd,hn⟩ := hDS hShare
  have h := hr hShare
  change d₀ r*continuumMomentPhysicalReduced u₀ (a,r)=d₁ r*continuumMomentPhysicalReduced u₁ (a,r) at h
  rw [←hd] at h
  have h' := mul_left_cancel₀ hn h
  unfold continuumMomentPhysicalReduced at h'
  exact mul_left_cancel₀ (by exact_mod_cast (hR.trans hRr).ne') h'

theorem continuumMomentPhysical_ae_eq_shared_of_pairings
    (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁)
    (u₀ u₁ : Lp ℂ 2 (volume:Measure R3)) (R : ℝ) (hR : 0<R)
    (hθ : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (d₀ d₁ : ℝ→ℂ) (hd₀ : Measurable d₀) (hd₁ : Measurable d₁)
    (C₀ C₁ : ℝ) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hB₀ : ∀ r,‖d₀ r‖≤C₀) (hB₁ : ∀ r,‖d₁ r‖≤C₁)
    (hdShare : ∀ᵐ r : ℝ ∂volume.restrict (Ioi R),continuumMomentRay θ₀ r=continuumMomentRay θ₁ r → d₀ r=d₁ r ∧ d₀ r≠0)
    (hMom : ∀ m : ℕ,0 < m → ∀ S : Set ContinuumSphere, MeasurableSet S →
      (∫ x,d₀ ‖x‖*u₀ x*continuumMomentPhysicalTail θ₀ m R S x)=
      (∫ x,d₁ ‖x‖*u₁ x*continuumMomentPhysicalTail θ₁ m R S x)) :
    ∀ᵐ x : R3, R<‖x‖ → continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖ → u₀ x=u₁ x := by
  have hEq := continuumMomentPhysical_ae_eq_shared θ₀ θ₁ hθ₀ hθ₁ u₀ u₁ R hR hθ
      d₀ d₁ hd₀ hd₁ C₀ C₁ hC₀ hC₁ hB₀ hB₁ hdShare (by
        intro m hm S hS
        rw [←continuumMomentPhysicalPairing θ₀ m R hR.le S hS u₀ d₀,
            ←continuumMomentPhysicalPairing θ₁ m R hR.le S hS u₁ d₁]
        exact hMom m hm S hS)
  have hEq' : ∀ᵐ p ∂continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ))),
      R<p.2 → continuumMomentRay θ₀ p.2=continuumMomentRay θ₁ p.2 →
      u₀ (p.2 • (p.1:R3))=u₁ (p.2 • (p.1:R3)) := by
    have he : (continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ)))).restrict (univ×ˢIoi R)=
        continuumSphereMeasure.prod (volume.restrict (Ioi R)) := by
      rw [←Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi hR.le)]
    rw [←he,ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)] at hEq
    filter_upwards [hEq] with p hp hr
    exact hp ⟨mem_univ _,hr⟩
  rw [←continuumPolarRealRadius_measurePreserving.map_eq,continuumPolarRealRadius_embedding.ae_map_iff] at hEq'
  have hEq'' : ∀ᵐ p ∂continuumReducedPolarMeasure,
      R<‖continuumPolarPoint p‖ → continuumMomentRay θ₀ ‖continuumPolarPoint p‖=continuumMomentRay θ₁ ‖continuumPolarPoint p‖ →
      u₀ (continuumPolarPoint p)=u₁ (continuumPolarPoint p) := by
    filter_upwards [hEq'] with p hp
    have hn : ‖continuumPolarPoint p‖=(p.2:ℝ) := by
      rw [continuumPolarPoint_smul,norm_smul,Real.norm_of_nonneg p.2.property.le]
      have hs : ‖(p.1:R3)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using p.1.property
      rw [hs,mul_one]
    rw [hn,continuumPolarPoint_smul]
    exact hp
  have hAC : continuumPolarMeasure ≪ continuumReducedPolarMeasure := by
    rw [continuumPolarMeasure_density]
    exact withDensity_absolutelyContinuous _ _
  have hFinal := (continuumPolarPoint_measurableEmbedding.ae_map_iff (μ:=continuumPolarMeasure) (p:=fun x : R3=>R<‖x‖ → continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖ → u₀ x=u₁ x)).mpr (hEq''.filter_mono hAC.ae_le)
  rw [continuumPolarPoint_measurePreserving.map_eq] at hFinal
  exact hFinal

end MolecularGround
