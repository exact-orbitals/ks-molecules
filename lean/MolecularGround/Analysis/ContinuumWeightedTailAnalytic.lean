module
public import MolecularGround.Analysis.ContinuumWeightedSourceAnalytic

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def continuumDistortionWeightedTail (m : ℕ) (θ τ : ℝ→ℝ) (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hθm : Measurable θ) (hτm : Measurable τ)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |τ r| ≤ T) (f : ContinuumL2) (z : ℂ) :
    ContinuumL2 :=
  continuumDistortionQPMultiplier θ τ B T hB hT hθm hτm hθ hτ z
    (continuumDistortionSourceMultiplier m θ B hB hθm hθ z f)

theorem continuumDistortionWeightedTail_analytic (m : ℕ) (θ τ : ℝ→ℝ) (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hθm : Measurable θ) (hτm : Measurable τ)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |τ r| ≤ T) (f : ContinuumL2) :
    AnalyticOnNhd ℂ (continuumDistortionWeightedTail m θ τ B T hB hT hθm hτm hθ hτ f) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z hz
  have h1 := continuumDistortionQPMultiplier_analytic θ τ B T hB hT hθm hτm hθ hτ z hz
  have h2 := continuumDistortionSource_analytic m θ B hB hθm hθ f z hz
  exact (h1.differentiableAt.clm_apply h2.differentiableAt).differentiableWithinAt

theorem continuumDistortionWeightedTail_ae (m : ℕ) (θ τ : ℝ→ℝ) (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hθm : Measurable θ) (hτm : Measurable τ)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |τ r| ≤ T) (f : ContinuumL2) (z : ℂ) :
    (continuumDistortionWeightedTail m θ τ B T hB hT hθm hτm hθ hτ f z : R3→ℂ)=ᵐ[volume]
      fun x=>continuumDistortionQPFactor θ τ z x*
        (continuumDistortionSourceFactor m θ z x*f x) := by
  unfold continuumDistortionWeightedTail
  filter_upwards [continuumDistortionQPMultiplier_ae θ τ B T hB hT hθm hτm hθ hτ z
    (continuumDistortionSourceMultiplier m θ B hB hθm hθ z f),
    continuumDistortionSource_ae m θ B hB hθm hθ z f] with x h1 h2
  rw [h1,h2]

end MolecularGround
