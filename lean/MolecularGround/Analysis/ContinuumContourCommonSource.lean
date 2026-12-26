module
public import MolecularGround.Analysis.ContinuumMatrixContourSymmetry
public import MolecularGround.Analysis.ContinuumSharedSlopeCartesian
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumSlopeWeightedSource (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (Smax : ℝ) (hSmax : 0≤Smax) (hτ : ∀ r,|r*deriv θ r|≤Smax)
    (g : ContinuumL2) : ContinuumL2 :=
  continuumBoundedMultiplier (fun x : R3=>continuumPhysicalSlope θ ‖x‖) (1+Smax) (by positivity)
    ((continuumPhysicalSlope_measurable θ hθ).comp measurable_norm)
    (fun x=>continuumPhysicalSlope_bound θ Smax hτ ‖x‖) g

theorem continuumSlopeWeightedSource_ae (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (Smax : ℝ) (hSmax : 0≤Smax) (hτ : ∀ r,|r*deriv θ r|≤Smax)
    (g : ContinuumL2) : (continuumSlopeWeightedSource θ hθ Smax hSmax hτ g : R3→ℂ)=ᵐ[volume] fun x=>continuumPhysicalSlope θ ‖x‖*g x :=
  continuumBoundedMultiplier_ae _ _ _ _ _ g

set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumContour_common_source_matrices (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ₀ θ₁ : ℝ→ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (B R Smax : ℝ) (hR : 0<R) (hB : 0≤B) (hSmax : 0≤Smax)
    (hθB₀ : ∀ r,|θ₀ r|≤B) (hθB₁ : ∀ r,|θ₁ r|≤B)
    (hτ₀ : ∀ r,|r*deriv θ₀ r|≤Smax) (hτ₁ : ∀ r,|r*deriv θ₁ r|≤Smax)
    (hleft₀ : ∀ r≤R,θ₀ r=0) (hleft₁ : ∀ r≤R,θ₁ r=0)
    (hangle : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (E : ℂ) (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3 ∂volume, continuumMomentRay θ₀ ‖x‖≠continuumMomentRay θ₁ ‖x‖ → g x=0) :
    let T₀ := mol.continuumContourOperator W θ₀ hθ₀ E R Smax hR hSmax hQ hτ₀
    let T₁ := mol.continuumContourOperator W θ₁ hθ₁ E R Smax hR hSmax hQ hτ₁
    let s₀ := fun j=>(continuumTestSource θ₀ hθ₀ B Smax R hR hB hSmax hθB₀ hτ₀ hleft₀ j).distorted 1
    let s₁ := fun j=>(continuumTestSource θ₁ hθ₁ B Smax R hR hB hSmax hθB₁ hτ₁ hleft₁ j).distorted 1
    IsUnit T₀ → IsUnit T₁ →
      (∀ i j,continuumMatrixResolvent T₀ (s₀ i) (s₀ j)=continuumMatrixResolvent T₁ (s₁ i) (s₁ j)) →
      ∀ j,continuumMatrixResolvent T₀ (continuumSlopeWeightedSource θ₀ hθ₀ Smax hSmax hτ₀ g) (s₀ j)=
        continuumMatrixResolvent T₁ (continuumSlopeWeightedSource θ₁ hθ₁ Smax hSmax hτ₁ g) (s₁ j) := by
  intro T₀ T₁ s₀ s₁ hT₀ hT₁ hMat
  let g₀ := continuumSlopeWeightedSource θ₀ hθ₀ Smax hSmax hτ₀ g
  let g₁ := continuumSlopeWeightedSource θ₁ hθ₁ Smax hSmax hτ₁ g
  intro j
  change continuumMatrixResolvent T₀ g₀ (s₀ j)=continuumMatrixResolvent T₁ g₁ (s₁ j)
  rw [mol.continuumContour_matrix_symm W hW θ₀ hθ₀ E R Smax hR hSmax hQ hτ₀ hT₀,
      mol.continuumContour_matrix_symm W hW θ₁ hθ₁ E R Smax hR hSmax hQ hτ₁ hT₁]
  let u₀ := continuumL2FormSolution T₀ (s₀ j)
  let u₁ := continuumL2FormSolution T₁ (s₁ j)
  have hU : ∀ᵐ x : R3,continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖→u₀ x=u₁ x :=
    continuumMatrixTest_pair_agreement θ₀ θ₁ hθ₀ hθ₁ B R Smax hR hB hSmax hθB₀ hθB₁ hτ₀ hτ₁ hleft₀ hleft₁ hangle u₀ u₁
      (fun i=>hMat j i)
  rw [continuumMatrixResolvent_solution,continuumMatrixResolvent_solution,continuumMatrixBilinear_apply,continuumMatrixBilinear_apply]
  apply integral_congr_ae
  filter_upwards [hU,hg,continuumPhysicalSlope_ae_shared_cartesian θ₀ θ₁ hθ₀ hθ₁ R hR hleft₀ hleft₁ hangle,
    continuumSlopeWeightedSource_ae θ₀ hθ₀ Smax hSmax hτ₀ g,continuumSlopeWeightedSource_ae θ₁ hθ₁ Smax hSmax hτ₁ g] with x hu hs hd hg₀ hg₁
  change g₀ x*u₀ x=g₁ x*u₁ x
  change g₀ x=continuumPhysicalSlope θ₀ ‖x‖*g x at hg₀
  change g₁ x=continuumPhysicalSlope θ₁ ‖x‖*g x at hg₁
  rw [hg₀,hg₁]
  by_cases h : continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖
  · rw [hu h,hd h]
  · rw [hs h,mul_zero,mul_zero,zero_mul,zero_mul]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumContour_common_source (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ₀ θ₁ : ℝ→ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (B R Smax : ℝ) (hR : 0<R) (hB : 0≤B) (hSmax : 0≤Smax)
    (hθB₀ : ∀ r,|θ₀ r|≤B) (hθB₁ : ∀ r,|θ₁ r|≤B)
    (hτ₀ : ∀ r,|r*deriv θ₀ r|≤Smax) (hτ₁ : ∀ r,|r*deriv θ₁ r|≤Smax)
    (hleft₀ : ∀ r≤R,θ₀ r=0) (hleft₁ : ∀ r≤R,θ₁ r=0)
    (hangle : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (E : ℂ) (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3 ∂volume, continuumMomentRay θ₀ ‖x‖≠continuumMomentRay θ₁ ‖x‖ → g x=0) :
    let T₀ := mol.continuumContourOperator W θ₀ hθ₀ E R Smax hR hSmax hQ hτ₀
    let T₁ := mol.continuumContourOperator W θ₁ hθ₁ E R Smax hR hSmax hQ hτ₁
    let s₀ := fun j=>(continuumTestSource θ₀ hθ₀ B Smax R hR hB hSmax hθB₀ hτ₀ hleft₀ j).distorted 1
    let s₁ := fun j=>(continuumTestSource θ₁ hθ₁ B Smax R hR hB hSmax hθB₁ hτ₁ hleft₁ j).distorted 1
    IsUnit T₀ → IsUnit T₁ →
      (∀ i j,continuumMatrixResolvent T₀ (s₀ i) (s₀ j)=continuumMatrixResolvent T₁ (s₁ i) (s₁ j)) →
      ∀ᵐ x : R3,continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖ →
        continuumL2FormSolution T₀ (continuumSlopeWeightedSource θ₀ hθ₀ Smax hSmax hτ₀ g) x=
        continuumL2FormSolution T₁ (continuumSlopeWeightedSource θ₁ hθ₁ Smax hSmax hτ₁ g) x := by
  intro T₀ T₁ s₀ s₁ hT₀ hT₁ hMat
  let g₀ := continuumSlopeWeightedSource θ₀ hθ₀ Smax hSmax hτ₀ g
  let g₁ := continuumSlopeWeightedSource θ₁ hθ₁ Smax hSmax hτ₁ g
  apply continuumMatrixTest_pair_agreement θ₀ θ₁ hθ₀ hθ₁ B R Smax hR hB hSmax hθB₀ hθB₁ hτ₀ hτ₁ hleft₀ hleft₁ hangle
    (continuumL2FormSolution T₀ g₀) (continuumL2FormSolution T₁ g₁)
  exact mol.continuumContour_common_source_matrices W hW θ₀ θ₁ hθ₀ hθ₁ B R Smax hR hB hSmax hθB₀ hθB₁ hτ₀ hτ₁
    hleft₀ hleft₁ hangle E hQ g hg hT₀ hT₁ hMat

end MolecularGround
