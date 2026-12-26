module
public import MolecularGround.Analysis.ContinuumEdgeCutoff
public import MolecularGround.Analysis.ContinuumFirstContourStretched
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumContour_solve (T : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (hT : IsUnit T) (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (B : ℝ) (hB : 0≤B) (hτ : ∀ r,|r*deriv θ r|≤B) (g : ContinuumL2) :
    ∃ u : ContinuumPhysicalH1,ContinuumWeakEquation continuumPhysicalH1Jet T
      (fun x=>continuumPhysicalSlope θ ‖x‖) u g := by
  let s := continuumSlopeWeightedSource θ hθ B hB hτ g
  exact ⟨Ring.inverse T ((continuumPhysicalH1Jet none).adjoint s),
    continuumGenerator_weak T hT θ g s (continuumSlopeWeightedSource_ae θ hθ B hB hτ g)⟩

set_option backward.isDefEq.respectTransparency false in
theorem continuumContour_weak_unique (T : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (hT : IsUnit T) (q : R3→ℂ) (g : R3→ℂ) (u v : ContinuumPhysicalH1)
    (hu : ContinuumWeakEquation continuumPhysicalH1Jet T q u g)
    (hv : ContinuumWeakEquation continuumPhysicalH1Jet T q v g) : u=v := by
  have hEq (w : ContinuumPhysicalH1) : inner ℂ w (T u)=inner ℂ w (T v) := (hu w).trans (hv w).symm
  have hzero : T u-T v=0 := by
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [inner_sub_right (𝕜:=ℂ),hEq,sub_self]
  have hInv := congrArg (fun w=>Ring.inverse T w) (sub_eq_zero.mp hzero)
  have h (w : ContinuumPhysicalH1) : Ring.inverse T (T w)=w := by
    exact congrArg (fun L : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1=>L w) (Ring.inverse_mul_cancel _ hT)
  rwa [h,h] at hInv

theorem continuumContour_solve_weighted (T : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (hT : IsUnit T) (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (B : ℝ) (hB : 0≤B) (hτ : ∀ r,|r*deriv θ r|≤B) (ν : ℝ→ℝ) (e K : ℝ)
    (hEst : ∀ (v : ContinuumPhysicalH1) (g : ContinuumL2) (hg : MemLp (continuumWeightedSourceRight ν g) 2 volume),
      ContinuumWeakEquation continuumPhysicalH1Jet T (fun x=>continuumPhysicalSlope θ ‖x‖) v g →
      Integrable (continuumWeightedKineticDensity continuumPhysicalH1Jet ν v) ∧
      Integrable (continuumWeightedMassDensity continuumPhysicalH1Jet ν e v) ∧
      continuumWeightedXNorm continuumPhysicalH1Jet ν e v ≤ K*‖hg.toLp _‖) :
    ∀ (g : ContinuumL2) (hg : MemLp (continuumWeightedSourceRight ν g) 2 volume),
      ∃ v : ContinuumPhysicalH1,
      ContinuumWeakEquation continuumPhysicalH1Jet T (fun x=>continuumPhysicalSlope θ ‖x‖) v g ∧
      Integrable (continuumWeightedKineticDensity continuumPhysicalH1Jet ν v) ∧
      Integrable (continuumWeightedMassDensity continuumPhysicalH1Jet ν e v) ∧
      continuumWeightedXNorm continuumPhysicalH1Jet ν e v ≤ K*‖hg.toLp _‖ := by
  intro g hg
  obtain ⟨v,hv⟩ := continuumContour_solve T hT θ hθ B hB hτ g
  exact ⟨v,hv,hEst v g hg hv⟩

end MolecularGround
