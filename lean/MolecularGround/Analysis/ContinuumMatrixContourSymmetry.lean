module
public import MolecularGround.Analysis.ContinuumMatrixGeneratorAgreement
public import MolecularGround.Analysis.ContinuumBilinearFormSymmetry
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumContour_matrix_symm (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ) (R Smax : ℝ) (hR : 0<R) (hSmax : 0≤Smax)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|r*deriv θ r|≤Smax)
    (hUnit : IsUnit (mol.continuumContourOperator W θ hθ E R Smax hR hSmax hQ hτ))
    (f g : ContinuumL2) :
    continuumMatrixResolvent (mol.continuumContourOperator W θ hθ E R Smax hR hSmax hQ hτ) f g=
      continuumMatrixResolvent (mol.continuumContourOperator W θ hθ E R Smax hR hSmax hQ hτ) g f := by
  let T := mol.continuumContourOperator W θ hθ E R Smax hR hSmax hQ hτ
  let J := continuumPhysicalH1Jet
  let u := Ring.inverse T ((J none).adjoint f)
  let v := Ring.inverse T ((J none).adjoint g)
  obtain ⟨uc,huc⟩ := continuumConjugateJet_exists J continuumPhysicalH1Gradient continuumPhysicalH1Representative u
  obtain ⟨vc,hvc⟩ := continuumConjugateJet_exists J continuumPhysicalH1Gradient continuumPhysicalH1Representative v
  have hTu : T u=(J none).adjoint f := congrArg (fun L : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1=>L ((J none).adjoint f)) (Ring.mul_inverse_cancel _ hUnit)
  have hTv : T v=(J none).adjoint g := congrArg (fun L : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1=>L ((J none).adjoint g)) (Ring.mul_inverse_cancel _ hUnit)
  have h := continuumTotalContourForm_bilinear_symm J W mol hW continuumPhysicalH1Gradient θ (fun r=>r*deriv θ r)
    hθ.continuous.measurable (measurable_id.mul (hθ.continuous_deriv (by simp)).measurable) E R Smax hR hSmax hQ hτ
    u v uc vc huc hvc
  change inner ℂ uc (T v)=inner ℂ vc (T u) at h
  rw [hTu,hTv,(J none).adjoint_inner_right,(J none).adjoint_inner_right,L2.inner_def,L2.inner_def] at h
  have hU : (∫ x,inner ℂ (J none uc x) (g x))=∫ x,g x*J none u x := by
    apply integral_congr_ae
    filter_upwards [huc none] with x hx
    rw [hx,RCLike.inner_apply]
    change g x*star (star (J none u x))=_
    rw [star_star]
  have hV : (∫ x,inner ℂ (J none vc x) (f x))=∫ x,f x*J none v x := by
    apply integral_congr_ae
    filter_upwards [hvc none] with x hx
    rw [hx,RCLike.inner_apply]
    change f x*star (star (J none v x))=_
    rw [star_star]
  rw [hU,hV] at h
  exact h

end MolecularGround
