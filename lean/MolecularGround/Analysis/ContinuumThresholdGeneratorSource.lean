module
public import MolecularGround.Analysis.ContinuumMatrixGeneratorAgreement
public import MolecularGround.Analysis.ContinuumPolynomialSourceWeight
public import MolecularGround.Analysis.ContinuumThresholdEnergyPhysical
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumThresholdIndexRaw (θ : ℝ→ℝ) {R : ℝ} (j : ContinuumTestIndex R) : R3→ℂ :=
  match j with
  | .inner f _ => f
  | .tail m _ S _ => continuumMomentPhysicalTail θ m R S

def ContinuumThresholdIndexHigher {R : ℝ} (j : ContinuumTestIndex R) : Prop :=
  match j with
  | .inner _ _ => True
  | .tail m _ _ _ => 3 ≤ m

theorem continuumThresholdIndexRaw_memLp (θ : ℝ→ℝ) (hθ : Continuous θ)
    (R : ℝ) (hR : 1≤R) (j : ContinuumTestIndex R) (hj : ContinuumThresholdIndexHigher j) :
    MemLp (continuumThresholdIndexRaw θ j) 2 volume ∧
    MemLp (fun x=>(Real.sqrt ‖x‖*(1+‖x‖))*‖continuumThresholdIndexRaw θ j x‖) 2 volume := by
  cases j with
  | inner f hf =>
      exact ⟨Lp.memLp f,(continuumInnerTest_polynomial_memLp R (by linarith) f (Lp.memLp f) hf).2⟩
  | tail m hm S hS =>
      exact ⟨continuumMomentPhysicalTail_memLp θ hθ m hm R (zero_lt_one.trans_le hR) S hS,
        (continuumMomentPhysicalTail_polynomial_memLp θ hθ R hR m hj S hS).2⟩

theorem continuumTestSource_endpoint_raw (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (B T R : ℝ) (hR : 0<R) (hB : 0≤B) (hT : 0≤T)
    (hBθ : ∀ r,|θ r|≤B) (hτ : ∀ r,|r*deriv θ r|≤T)
    (hflat : ∀ r≤R,θ r=0) (j : ContinuumTestIndex R) :
    (((continuumTestSource θ hθ B T R hR hB hT hBθ hτ hflat j).distorted 1):R3→ℂ)=ᵐ[volume]
      fun x=>continuumPhysicalSlope θ ‖x‖*continuumThresholdIndexRaw θ j x := by
  cases j with
  | inner f hf =>
      change (f : R3→ℂ)=ᵐ[volume] fun x=>continuumPhysicalSlope θ ‖x‖*f x
      filter_upwards [hf] with x hx
      by_cases hr : ‖x‖≤R
      · rw [continuumPhysicalSlope_inner θ hθ R hflat _ hr,one_mul]
      · rw [hx (lt_of_not_ge hr),mul_zero]
  | tail m hm S hS =>
      have h := continuumAnalyticTailSource_contour θ hθ B T R hR hB hT hBθ hτ hflat m hm S hS 1
      filter_upwards [h] with x hx
      change _=continuumPhysicalSlope θ ‖x‖*continuumMomentPhysicalTail θ m R S x
      change (continuumAnalyticTailSource θ hθ B T R hR hB hT hBθ hτ hflat m hm S hS).distorted (1:ℂ) x=continuumDistortionQPFactor θ (fun r=>r*deriv θ r) 1 x*continuumMomentPhysicalTail (fun r=>1*θ r) m R S x at hx
      rw [show (fun r=>1*θ r)=θ by funext r;rw [one_mul],continuumPhysicalSlope_sourceFactor] at hx
      exact hx

set_option backward.isDefEq.respectTransparency false in
theorem continuumGenerator_weak (T : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (hT : IsUnit T) (θ : ℝ→ℝ) (g : R3→ℂ) (s : ContinuumL2)
    (hs : (s:R3→ℂ)=ᵐ[volume] fun x=>continuumPhysicalSlope θ ‖x‖*g x) :
    ContinuumWeakEquation continuumPhysicalH1Jet T (fun x=>continuumPhysicalSlope θ ‖x‖)
      (Ring.inverse T ((continuumPhysicalH1Jet none).adjoint s)) g := by
  intro u
  have h := congrArg (fun L : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1=>L ((continuumPhysicalH1Jet none).adjoint s)) (Ring.mul_inverse_cancel _ hT)
  change T (Ring.inverse T ((continuumPhysicalH1Jet none).adjoint s))=(continuumPhysicalH1Jet none).adjoint s at h
  rw [h]
  have hAdj : inner ℂ u ((continuumPhysicalH1Jet none).adjoint s)=inner ℂ (continuumPhysicalH1Jet none u) s := (continuumPhysicalH1Jet none).adjoint_inner_right u s
  rw [hAdj,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx,continuumComplex_inner_eq_star]
  ring

theorem continuumGenerator_matrix (T : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (θ : ℝ→ℝ) (g : R3→ℂ) (s f : ContinuumL2)
    (hs : (s:R3→ℂ)=ᵐ[volume] fun x=>continuumPhysicalSlope θ ‖x‖*g x) :
    continuumMatrixResolvent T f s=∫ x,continuumPhysicalSlope θ ‖x‖*
      continuumPhysicalH1Jet none (Ring.inverse T ((continuumPhysicalH1Jet none).adjoint f)) x*g x := by
  rw [continuumMatrixResolvent_solution,continuumMatrixBilinear_apply]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx,continuumL2FormSolution]
  ring

end MolecularGround
