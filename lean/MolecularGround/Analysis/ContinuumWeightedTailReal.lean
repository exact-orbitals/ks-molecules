module
public import MolecularGround.Analysis.ContinuumWeightedTailAnalytic

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentPhysicalTail_measurable (θ : ℝ→ℝ) (hθ : Continuous θ)
    (m : ℕ) (R : ℝ) (S : Set ContinuumSphere) (hS : MeasurableSet S) :
    Measurable (continuumMomentPhysicalTail θ m R S) := by
  unfold continuumMomentPhysicalTail
  apply continuumPhysicalPolarExtend_measurable
  have hm' : Measurable (fun p : ContinuumPolar=>continuumMomentReducedTail θ m R S (p.1,(p.2:ℝ))) :=
    (continuumMomentReducedTail_measurable θ hθ m R S hS).comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  exact hm'.div (Complex.continuous_ofReal.measurable.comp (measurable_subtype_coe.comp measurable_snd))

theorem continuumDistortionWeightedTail_real (m : ℕ) (hm : 0 < m) (θ : ℝ→ℝ)
    (hθs : ContDiff ℝ ∞ θ)
    (B T R σ : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |r*deriv θ r| ≤ T)
    (hsmall : |σ| * T ≤ 1/2) (hflat : ∀ r ≤ R,θ r=0)
    (S : Set ContinuumSphere) (hS : MeasurableSet S) (f : ContinuumL2)
    (hf : f=ᵐ[volume] continuumMomentPhysicalTail (fun _=>0) m R S) :
    (continuumDistortionWeightedTail m θ (fun r=>r*deriv θ r) B T hB hT
      hθs.continuous.measurable (measurable_id.mul ((hθs.continuous_deriv (by simp)).measurable))
      hθ hτ f (-(σ:ℂ)*Complex.I) : R3→ℂ)=ᵐ[volume]
      continuumRealWarpWeightedSource θ σ f := by
  have hMeas := continuumMomentPhysicalTail_measurable (fun _=>0) continuous_const m R S hS
  have hLp := continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS
  have hEq := continuumRealWarp_congr_ae θ hθs σ T B R hR hT hB hsmall hθ hτ hflat
    f (continuumMomentPhysicalTail (fun _=>0) m R S) (Lp.stronglyMeasurable f).measurable hMeas
    (Lp.memLp f) hLp hf
  have htail := continuumRealWarp_tailSource_ae θ hθs σ T B R hR hT hB hsmall hθ hτ (hflat R le_rfl) m S
  filter_upwards [continuumDistortionWeightedTail_ae m θ (fun r=>r*deriv θ r) B T hB hT
    hθs.continuous.measurable (measurable_id.mul ((hθs.continuous_deriv (by simp)).measurable))
    hθ hτ f (-(σ:ℂ)*Complex.I),hf,hEq,htail] with x h1 h2 h3 h4
  rw [h1,h2]
  unfold continuumDistortionQPFactor continuumRealWarpWeightedSource
  rw [continuumComplexContourQP_realWarp θ σ ‖x‖,Complex.real_smul,h3,h4]

end MolecularGround
