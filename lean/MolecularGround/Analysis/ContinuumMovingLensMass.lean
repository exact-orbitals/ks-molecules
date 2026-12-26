module
public import MolecularGround.Analysis.ContinuumLensAdmissible
public import MolecularGround.Analysis.ContinuumMovingContourBound
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumContour_solution_eq (A : ContinuumPhysicalH1 →L[ℂ] ContinuumPhysicalH1)
    (hA : IsUnit A) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (T : ℝ) (hT : 0 ≤ T)
    (hτ : ∀ r,|r*deriv θ r| ≤ T) (g : ContinuumL2) (v : ContinuumPhysicalH1)
    (hv : ContinuumWeakEquation continuumPhysicalH1Jet A (fun x=>continuumPhysicalSlope θ ‖x‖) v g) :
    continuumL2FormSolution A (continuumSlopeWeightedSource θ hθ T hT hτ g)=continuumPhysicalH1Jet none v := by
  let s := continuumSlopeWeightedSource θ hθ T hT hτ g
  let y := Ring.inverse A ((continuumPhysicalH1Jet none).adjoint s)
  have hy := continuumGenerator_weak A hA θ g s (continuumSlopeWeightedSource_ae θ hθ T hT hτ g)
  have hEq : A y=A v := by
    apply ext_inner_left ℂ
    intro u
    exact (hy u).trans (hv u).symm
  have hInv := congrArg (fun T : ContinuumPhysicalH1 →L[ℂ] ContinuumPhysicalH1=>T y)
        (Ring.inverse_mul_cancel A hA)
  change (Ring.inverse A) (A y)=y at hInv
  have hInv' := congrArg (fun T : ContinuumPhysicalH1 →L[ℂ] ContinuumPhysicalH1=>T v)
        (Ring.inverse_mul_cancel A hA)
  change (Ring.inverse A) (A v)=v at hInv'
  have hY := hInv.symm.trans ((congrArg (fun z : ContinuumPhysicalH1=>(Ring.inverse A) z) hEq).trans hInv')
  change continuumPhysicalH1Jet none y=continuumPhysicalH1Jet none v
  rw [hY]

theorem continuumMovingAnnulusMass_le (v : ContinuumPhysicalH1) (ρ Eabs K : ℝ)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hE : 0 ≤ Eabs)
    (hKI : Integrable (continuumWeightedKineticDensity continuumPhysicalH1Jet (fun _=>0) v))
    (hMI : Integrable (continuumWeightedMassDensity continuumPhysicalH1Jet (fun _=>0) Eabs v)) :
    l2NormOn (continuumAnnulus (ρ/K) (K*ρ)) (continuumPhysicalH1Jet none v) ≤
      Real.sqrt (K*ρ)*continuumWeightedXNorm continuumPhysicalH1Jet (fun _=>0) Eabs v := by
  have hp : continuumAnnulus (ρ/K) (K*ρ)⊆ball (0:R3) (K*ρ) := fun x hx=>by
    simpa [mem_ball,dist_zero_right] using hx.2
  exact (l2NormOn_mono hp ((Lp.memLp _).restrict _)).trans
    (continuumMovingBallMass_le v (K*ρ) Eabs (mul_nonneg hK hρ) hE hKI hMI)

end MolecularGround
