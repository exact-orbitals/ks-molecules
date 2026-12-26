module
public import MolecularGround.Analysis.ContinuumMomentPhysicalSource
open MeasureTheory Set Filter
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentPhysicalPairing (θ : ℝ→ℝ) (m : ℕ) (R : ℝ) (hR : 0≤R)
    (S : Set ContinuumSphere) (hS : MeasurableSet S) (u : R3→ℂ) (d : ℝ→ℂ) :
    (∫ x,d ‖x‖*u x*continuumMomentPhysicalTail θ m R S x) =
    ∫ p in S×ˢ(univ:Set ℝ),d p.2*continuumMomentPhysicalReduced u p/(continuumMomentRay θ p.2)^m
      ∂continuumSphereMeasure.prod (volume.restrict (Ioi R)) := by
  rw [continuum_integral_polar,continuumPolarMeasure_density]
  let D := fun p : ContinuumPolar=>ENNReal.ofReal ((p.2:ℝ)^2)
  have hd : Measurable D := ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  let f := fun p : ContinuumSphere×ℝ=>d p.2*continuumMomentPhysicalReduced u p*continuumMomentReducedTail θ m R S p
  have he : (∫ p : ContinuumPolar,(D p).toReal •
        (d ‖continuumPolarPoint p‖*u (continuumPolarPoint p)*continuumMomentPhysicalTail θ m R S (continuumPolarPoint p))
          ∂continuumReducedPolarMeasure)=
      ∫ p : ContinuumPolar,f (p.1,(p.2:ℝ)) ∂continuumReducedPolarMeasure := by
    apply integral_congr_ae
    filter_upwards with p
    have hp : 0<(p.2:ℝ) := p.2.property
    have hn : ‖continuumPolarPoint p‖=(p.2:ℝ) := by
      rw [continuumPolarPoint_smul,norm_smul,Real.norm_of_nonneg hp.le]
      have hs : ‖(p.1:R3)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using p.1.property
      rw [hs,mul_one]
    rw [hn,continuumMomentPhysicalTail_apply,continuumPolarPoint_smul]
    unfold f D continuumMomentPhysicalReduced
    rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul]
    push_cast
    field_simp [show ((p.2:ℝ):ℂ)≠0 by exact_mod_cast hp.ne']
  rw [he]
  rw [show (∫ p : ContinuumPolar,f (p.1,(p.2:ℝ)) ∂continuumReducedPolarMeasure)=
      ∫ p,f p ∂continuumSphereMeasure.prod (volume.restrict (Ioi (0:ℝ))) from continuumPolarRealRadius_measurePreserving.integral_comp
        continuumPolarRealRadius_embedding f]
  have hf : f=(S×ˢIoi R).indicator (fun p : ContinuumSphere×ℝ=>d p.2*continuumMomentPhysicalReduced u p/(continuumMomentRay θ p.2)^m) := by
    funext p
    unfold f continuumMomentReducedTail
    by_cases hp : p∈S×ˢIoi R <;> simp [hp,div_eq_mul_inv]
  rw [hf,integral_indicator (hS.prod measurableSet_Ioi)]
  rw [←Measure.prod_restrict,←Measure.prod_restrict] 
  simp [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hR)]

end MolecularGround
