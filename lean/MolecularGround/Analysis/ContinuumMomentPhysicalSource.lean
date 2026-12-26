module
public import MolecularGround.Analysis.ContinuumPhysicalPolarExtension
open MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumMomentReducedTail (θ : ℝ→ℝ) (m : ℕ) (R : ℝ) (S : Set ContinuumSphere)
    (p : ContinuumSphere×ℝ) : ℂ :=
  (S×ˢIoi R).indicator (fun p : ContinuumSphere×ℝ=>((continuumMomentRay θ p.2)^m)⁻¹) p

theorem continuumMomentReducedTail_measurable (θ : ℝ→ℝ) (hθ : Continuous θ) (m : ℕ) (R : ℝ)
    (S : Set ContinuumSphere) (hS : MeasurableSet S) :
    Measurable (continuumMomentReducedTail θ m R S) := by
  unfold continuumMomentReducedTail
  exact (((continuumMomentRay_continuous θ hθ).measurable.comp measurable_snd).pow_const m).inv.indicator (hS.prod measurableSet_Ioi)

theorem continuumMomentReducedTail_memLp (θ : ℝ→ℝ) (hθ : Continuous θ) (m : ℕ) (hm : 0 < m)
    (R : ℝ) (hR : 0<R) (S : Set ContinuumSphere) (hS : MeasurableSet S) :
    MemLp (fun p : ContinuumPolar=>continuumMomentReducedTail θ m R S (p.1,(p.2:ℝ))) 2 continuumReducedPolarMeasure := by
  have hI := continuumMomentInversePower_memLp θ hθ R hR m hm
  have hFull : MemLp (fun p : ContinuumSphere×ℝ=>((continuumMomentRay θ p.2)^m)⁻¹) 2
      ((continuumSphereMeasure.restrict S).prod (volume.restrict (Ioi R))) := hI.comp_snd _
  rw [Measure.prod_restrict] at hFull
  have hFull' := (memLp_indicator_iff_restrict (hS.prod measurableSet_Ioi).nullMeasurableSet).2 hFull
  have hRes : MemLp (continuumMomentReducedTail θ m R S) 2 (continuumSphereMeasure.prod (volume.restrict (Ioi 0))) := hFull'.mono_measure (Measure.prod_mono (le_rfl : continuumSphereMeasure≤continuumSphereMeasure) Measure.restrict_le_self)
  exact hRes.comp_measurePreserving continuumPolarRealRadius_measurePreserving

def continuumMomentPhysicalTail (θ : ℝ→ℝ) (m : ℕ) (R : ℝ) (S : Set ContinuumSphere) : R3→ℂ :=
  continuumPhysicalPolarExtend (fun p=>continuumMomentReducedTail θ m R S (p.1,(p.2:ℝ))/((p.2:ℝ):ℂ))

theorem continuumMomentPhysicalTail_memLp (θ : ℝ→ℝ) (hθ : Continuous θ) (m : ℕ) (hm : 0 < m)
    (R : ℝ) (hR : 0<R) (S : Set ContinuumSphere) (hS : MeasurableSet S) :
    MemLp (continuumMomentPhysicalTail θ m R S) 2 volume := by
  have hm' : Measurable (fun p : ContinuumPolar=>continuumMomentReducedTail θ m R S (p.1,(p.2:ℝ))) :=
    (continuumMomentReducedTail_measurable θ hθ m R S hS).comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  apply continuumPhysicalPolarExtend_memLp
  · exact hm'.div (Complex.continuous_ofReal.measurable.comp (measurable_subtype_coe.comp measurable_snd))
  · exact continuumReducedPolar_divRadius_memLp _ hm' (continuumMomentReducedTail_memLp θ hθ m hm R hR S hS)

theorem continuumMomentPhysicalTail_apply (θ : ℝ→ℝ) (m : ℕ) (R : ℝ) (S : Set ContinuumSphere)
    (p : ContinuumPolar) :
    continuumMomentPhysicalTail θ m R S (continuumPolarPoint p)=
      continuumMomentReducedTail θ m R S (p.1,(p.2:ℝ))/((p.2:ℝ):ℂ) :=
  continuumPhysicalPolarExtend_apply _ p

end MolecularGround
