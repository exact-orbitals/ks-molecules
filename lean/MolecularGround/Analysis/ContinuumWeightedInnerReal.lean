module
public import MolecularGround.Analysis.ContinuumMatrixPairing
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumDistortionWeightedInner_real (θ : ℝ→ℝ) (hθs : ContDiff ℝ ∞ θ)
    (B T R σ : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |r*deriv θ r| ≤ T)
    (hsmall : |σ| * T ≤ 1/2) (hflat : ∀ r ≤ R,θ r=0)
    (f : ContinuumL2) (hf : ∀ᵐ x ∂volume, R<‖x‖ → f x=0) :
    f=ᵐ[volume] continuumRealWarpWeightedSource θ σ f := by
  let g : R3→ℂ := (closedBall 0 R).indicator f
  have hgm : Measurable g := (Lp.stronglyMeasurable f).measurable.indicator measurableSet_closedBall
  have hg : MemLp g 2 volume := (Lp.memLp f).indicator measurableSet_closedBall.nullMeasurableSet
  have hfg : f=ᵐ[volume] g := by
    filter_upwards [hf] with x hx
    unfold g
    by_cases hr : x∈closedBall (0:R3) R
    · rw [indicator_of_mem hr]
    · have hr' : R<‖x‖ := by simpa [mem_closedBall,dist_zero_right,not_le] using hr
      rw [indicator_of_notMem hr,hx hr']
  have hgzero : ∀ x,R<‖x‖ → g x=0 := by
    intro x hx
    exact indicator_of_notMem (by simpa [mem_closedBall,dist_zero_right] using hx.not_ge) _
  have hEq := continuumRealWarp_congr_ae θ hθs σ T B R hR hT hB hsmall hθ hτ hflat
    f g (Lp.stronglyMeasurable f).measurable hgm (Lp.memLp f) hg hfg
  have hgWarp := continuumRealWarp_innerSource θ hθs σ T B R hR hT hB hsmall hθ hτ hflat g hgzero
  filter_upwards [hfg,hEq] with x hx hy
  rw [hgWarp] at hy
  unfold continuumRealWarpWeightedSource
  rw [hx,hy]
  by_cases hr : ‖x‖≤R
  · rw [continuumRealDistortionSlope_eq_one θ hθs σ R hflat _ hr,one_smul]
  · rw [hgzero x (lt_of_not_ge hr),smul_zero]

end MolecularGround
