module
public import MolecularGround.Analysis.ContinuumMomentPhysicalAE
public import MolecularGround.Analysis.ContinuumFredholmPhase
public import MolecularGround.Analysis.ContinuumContourMatrixCompare
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumPhysicalSlope (θ : ℝ→ℝ) (r : ℝ) : ℂ :=
  continuumContourQP (θ r) (r*deriv θ r)

theorem continuumPhysicalSlope_nonzero (θ : ℝ→ℝ) (r : ℝ) :
    continuumPhysicalSlope θ r≠0 := by
  unfold continuumPhysicalSlope continuumContourQP
  apply mul_ne_zero (Complex.exp_ne_zero _)
  intro h
  have hh := congrArg Complex.re h
  simp [Complex.mul_re] at hh

theorem continuumPhysicalSlope_inner (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R : ℝ) (hflat : ∀ r≤R,θ r=0) (r : ℝ) (hr : r≤R) :
    continuumPhysicalSlope θ r=1 := by
  unfold continuumPhysicalSlope continuumContourQP
  rw [hflat r hr,continuumDeriv_flat_left θ hθ R 0 r hflat hr]
  simp

theorem continuumPhysicalSlope_measurable (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) :
    Measurable (continuumPhysicalSlope θ) := by
  unfold continuumPhysicalSlope continuumContourQP
  have hD := (hθ.continuous_deriv (by simp)).measurable
  have hM := hθ.continuous.measurable
  fun_prop

theorem continuumPhysicalSlope_bound (θ : ℝ→ℝ) (Smax : ℝ) (hτ : ∀ r,|r*deriv θ r|≤Smax) (r : ℝ) :
    ‖continuumPhysicalSlope θ r‖≤1+Smax := by
  unfold continuumPhysicalSlope
  exact (continuumContourQP_norm (θ r) (r*deriv θ r)).2.trans (by linarith [hτ r])

theorem continuumPhysicalSlope_ae_shared (θ₀ θ₁ : ℝ→ℝ)
    (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁) (R : ℝ) (hR : 0<R)
    (hangle : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi R),continuumMomentRay θ₀ r=continuumMomentRay θ₁ r →
      continuumPhysicalSlope θ₀ r=continuumPhysicalSlope θ₁ r ∧ continuumPhysicalSlope θ₀ r≠0 := by
  let S := {r : ℝ | R<r ∧ continuumMomentRay θ₀ r=continuumMomentRay θ₁ r}
  have hEq : ∀ r∈S,θ₀ r=θ₁ r := fun r hr=>
    continuumMomentRay_common_angle θ₀ θ₁ r (hR.trans hr.1) (hangle r hr.1.le) hr.2
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=R)),
    ae_mono Measure.restrict_le_self (continuumMoment_ae_accPt S)] with r hr ha hShared
  have hS : r∈S := ⟨hr,hShared⟩
  have hU : UniqueDiffWithinAt ℝ S r := uniqueDiffWithinAt_iff_accPt.mpr (ha hS)
  have h0 := (hθ₀.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt (s:=S)
  have h1 := ((hθ₁.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt (s:=S)).congr hEq (hEq r hS)
  have hd := (h0.derivWithin hU).symm.trans (h1.derivWithin hU)
  exact ⟨by unfold continuumPhysicalSlope;rw [hEq r hS,hd],continuumPhysicalSlope_nonzero θ₀ r⟩

theorem continuumPhysicalSlope_sourceFactor (θ : ℝ→ℝ) (x : R3) :
    continuumDistortionQPFactor θ (fun r=>r*deriv θ r) 1 x=continuumPhysicalSlope θ ‖x‖ := by
  unfold continuumDistortionQPFactor continuumComplexContourQP continuumPhysicalSlope continuumContourQP
  simp [mul_comm]

end MolecularGround
