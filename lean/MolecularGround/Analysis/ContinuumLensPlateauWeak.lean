module
public import MolecularGround.Analysis.ContinuumLensMatrixMoments
public import MolecularGround.Analysis.ContinuumPlateauWeakOperator
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumContour_lens_plateau_weak (mol : Molecule)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hQ : ∀ a,4*‖mol.position a‖+1 ≤ R)
    (hτ : ∀ r,|r*deriv θ r| ≤ T) (α : ℝ) (Ω : Set R3)
    (hplateau : ∀ x∈Ω, R ≤ ‖x‖ ∧ θ ‖x‖=α ∧ ‖x‖*deriv θ ‖x‖=0)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3, x ∈ Ω → g x=0) :
    let A := mol.continuumContourOperator W θ hθ E R T hR hT hQ hτ
    let s := continuumSlopeWeightedSource θ hθ T hT hτ g
    let u := continuumL2FormSolution A s
    IsUnit A → HasWeakLaplacianIn Ω u (fun x=>mol.continuumPlateauRealCoefficient α E x*u x) := by
  intro A s u hA
  let v := Ring.inverse A ((continuumPhysicalH1Jet none).adjoint s)
  have hweak := continuumGenerator_weak A hA θ g s (continuumSlopeWeightedSource_ae θ hθ T hT hτ g)
  change HasWeakLaplacianIn Ω (continuumPhysicalH1Jet none v) _
  apply continuumPlateauWeakLaplacian continuumPhysicalH1Jet W mol hW continuumPhysicalH1Gradient
    continuumPhysicalH1Representative θ (fun r=>r*deriv θ r) hθ.continuous.measurable
    (measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable)) E R T hR hT hQ hτ α Ω hplateau v
  intro w hw
  change inner ℂ w (A v)=0
  rw [hweak w]
  apply integral_eq_zero_of_ae
  filter_upwards [hw,hg] with x hx hxg
  by_cases h : x∈Ω
  · simp [hxg h]
  · simp [hx h]

end MolecularGround
