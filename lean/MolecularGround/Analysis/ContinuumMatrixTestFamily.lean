module
public import MolecularGround.Analysis.ContinuumMatrixLocalIdentity
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

structure ContinuumAnalyticSource (θ : ℝ→ℝ) where
  physical : ContinuumL2
  distorted : ℂ → ContinuumL2
  analytic : AnalyticOnNhd ℂ distorted univ
  real_eq : ∀ᶠ σ : ℝ in 𝓝 0,distorted (-(σ:ℂ)*Complex.I)=ᵐ[volume] continuumRealWarpWeightedSource θ σ physical

theorem continuumSmallDistortion_eventually (T : ℝ) :
    ∀ᶠ σ : ℝ in 𝓝 0,|σ| * T≤1/2 := by
  have hc : Continuous (fun σ : ℝ=>|σ| * T) := by fun_prop
  have h := hc.continuousAt (x:=(0:ℝ))
  exact (h.eventually (gt_mem_nhds (by simp : |(0:ℝ)| * T<1/2))).mono (fun _ hs=>hs.le)

def continuumAnalyticInnerSource (θ : ℝ→ℝ) (hθs : ContDiff ℝ ∞ θ)
    (B T R : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |r*deriv θ r| ≤ T)
    (hflat : ∀ r ≤ R,θ r=0)
    (f : ContinuumL2) (hf : ∀ᵐ x ∂volume, R<‖x‖ → f x=0) :
    ContinuumAnalyticSource θ where
  physical := f
  distorted := fun _=>f
  analytic := analyticOnNhd_const
  real_eq := (continuumSmallDistortion_eventually T).mono fun σ hs=>
    continuumDistortionWeightedInner_real θ hθs B T R σ hR hB hT hθ hτ hs hflat f hf

def continuumAnalyticTailSource (θ : ℝ→ℝ) (hθs : ContDiff ℝ ∞ θ)
    (B T R : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |r*deriv θ r| ≤ T)
    (hflat : ∀ r ≤ R,θ r=0)
    (m : ℕ) (hm : 0 < m) (S : Set ContinuumSphere) (hS : MeasurableSet S) :
    ContinuumAnalyticSource θ where
  physical := (continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS).toLp _
  distorted := continuumDistortionWeightedTail m θ (fun r=>r*deriv θ r) B T hB hT
    hθs.continuous.measurable (measurable_id.mul ((hθs.continuous_deriv (by simp)).measurable))
    hθ hτ ((continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS).toLp _)
  analytic := continuumDistortionWeightedTail_analytic m θ _ B T hB hT _ _ hθ hτ _
  real_eq := (continuumSmallDistortion_eventually T).mono fun σ hs=>
    continuumDistortionWeightedTail_real m hm θ hθs B T R σ hR hB hT hθ hτ hs hflat S hS _
      (continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS).coeFn_toLp

theorem continuumAnalyticTailSource_contour (θ : ℝ→ℝ) (hθs : ContDiff ℝ ∞ θ)
    (B T R : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |r*deriv θ r| ≤ T)
    (hflat : ∀ r ≤ R,θ r=0)
    (m : ℕ) (hm : 0 < m) (S : Set ContinuumSphere) (hS : MeasurableSet S) (t : ℝ) :
    ((continuumAnalyticTailSource θ hθs B T R hR hB hT hθ hτ hflat m hm S hS).distorted (t:ℂ) : R3→ℂ)=ᵐ[volume]
      fun x=>continuumDistortionQPFactor θ (fun r=>r*deriv θ r) (t:ℂ) x*
        continuumMomentPhysicalTail (fun r=>t*θ r) m R S x := by
  let f := (continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS).toLp _
  have hf : f=ᵐ[volume] continuumMomentPhysicalTail (fun _=>0) m R S :=
    (continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS).coeFn_toLp
  change (continuumDistortionWeightedTail m θ _ B T hB hT _ _ hθ hτ f (t:ℂ) : R3→ℂ)=ᵐ[volume] _
  filter_upwards [continuumDistortionWeightedTail_ae m θ (fun r=>r*deriv θ r) B T hB hT
    hθs.continuous.measurable (measurable_id.mul ((hθs.continuous_deriv (by simp)).measurable))
    hθ hτ f (t:ℂ),hf,continuumDistortionSourceFactor_tail m θ t R S] with x h1 h2 h3
  rw [h1,h2,h3]

end MolecularGround
