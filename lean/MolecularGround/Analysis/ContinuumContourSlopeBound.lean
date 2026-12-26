module
public import MolecularGround.Analysis.ContinuumLensPlateauWeak
open MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumContourOperator_bound_irrel (mol : Molecule)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ) (R T T' : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hT' : 0 ≤ T') (hQ : ∀ a,4*‖mol.position a‖+1 ≤ R)
    (hτ : ∀ r,|r*deriv θ r| ≤ T) (hτ' : ∀ r,|r*deriv θ r| ≤ T') :
    mol.continuumContourOperator W θ hθ E R T hR hT hQ hτ =
      mol.continuumContourOperator W θ hθ E R T' hR hT' hQ hτ' := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  unfold Molecule.continuumContourOperator
  exact (continuumTotalContourForm_exact_density continuumPhysicalH1Jet W mol hW continuumPhysicalH1Gradient
      θ (fun r=>r*deriv θ r) hθ.continuous.measurable (measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable)) E R T hR hT hQ hτ u v).trans
    (continuumTotalContourForm_exact_density continuumPhysicalH1Jet W mol hW continuumPhysicalH1Gradient
      θ (fun r=>r*deriv θ r) hθ.continuous.measurable (measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable)) E R T' hR hT' hQ hτ' u v).symm

theorem continuumSlopeWeightedSource_bound_irrel (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (T T' : ℝ) (hT : 0 ≤ T) (hT' : 0 ≤ T') (hτ : ∀ r,|r*deriv θ r| ≤ T) (hτ' : ∀ r,|r*deriv θ r| ≤ T')
    (g : ContinuumL2) :
    continuumSlopeWeightedSource θ hθ T hT hτ g=continuumSlopeWeightedSource θ hθ T' hT' hτ' g := by
  apply Lp.ext
  exact (continuumSlopeWeightedSource_ae θ hθ T hT hτ g).trans (continuumSlopeWeightedSource_ae θ hθ T' hT' hτ' g).symm

end MolecularGround
