module
public import MolecularGround.Analysis.ContinuumContourMatrixCompare
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

set_option backward.isDefEq.respectTransparency false in
theorem continuumZeroTestSource_endpoint (B R Smax : ℝ) (hR : 0<R) (hB : 0≤B) (hSmax : 0≤Smax)
    (j : ContinuumTestIndex R) :
    (continuumTestSource (fun _=>0) contDiff_const B Smax R hR hB hSmax
      (fun _=>by simpa using hB) (by simpa using hSmax) (by simp) j).distorted 1=continuumTestPhysical R hR j := by
  cases j with
  | inner f hf => rfl
  | tail m hm S hS =>
    apply Lp.ext
    have h := continuumAnalyticTailSource_contour (fun _=>0) contDiff_const B Smax R hR hB
      hSmax (fun _=>by simpa using hB) (by simpa using hSmax) (by simp) m hm S hS 1
    filter_upwards [h,(continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS).coeFn_toLp] with x hx hy
    change (continuumAnalyticTailSource (fun _=>0) contDiff_const B Smax R hR hB
      hSmax (fun _=>by simpa using hB) (by simpa using hSmax) (by simp) m hm S hS).distorted 1 x=_
    change _= ((continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS).toLp _) x
    norm_num at hx
    rw [hx,hy]
    simp [continuumDistortionQPFactor,continuumComplexContourQP]

theorem Molecule.continuumContourOperator_zero (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (E : ℂ) (R Smax : ℝ) (hR : 0<R) (hSmax : 0≤Smax)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) :
    mol.continuumContourOperator W (fun _=>0) contDiff_const E R Smax hR hSmax hQ (by simpa using hSmax)=
      continuumRealCoulombForm continuumPhysicalH1Jet W E := by
  unfold Molecule.continuumContourOperator
  have he : (fun r : ℝ=>r*deriv (fun _ : ℝ=>(0:ℝ)) r)=fun _=>0 := by funext r;simp
  -- The coefficient values, rather than their norm witnesses, determine the form.
  unfold continuumTotalContourForm
  rw [continuumCoefficientOperator_zero _ _ ?_,add_zero]
  intro i j x
  have hz := continuumPhysicalContourCoefficients_zero mol E R Smax hR hSmax hQ i j x
  unfold Molecule.continuumPhysicalContourCoefficients at hz ⊢
  simpa [he] using hz

end MolecularGround
