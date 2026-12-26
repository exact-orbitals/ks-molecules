module
public import MolecularGround.Analysis.ContinuumContourRadius
public import MolecularGround.Analysis.ContinuumContourCompareCommonSource
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
theorem Molecule.continuumContour_profile_compare (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (R A₀ A₁ B₀ B₁ T₀ T₁ a₀ a₁ e γ : ℝ)
    (hR : 0 < R) (hRA₀ : R ≤ A₀) (hRA₁ : R ≤ A₁)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁)
    (hθB₀ : ∀ r,|θ₀ r| ≤ B₀) (hθB₁ : ∀ r,|θ₁ r| ≤ B₁)
    (hτ₀ : ∀ r,|r*deriv θ₀ r| ≤ T₀) (hτ₁ : ∀ r,|r*deriv θ₁ r| ≤ T₁)
    (hleft₀ : ∀ r ≤ R,θ₀ r=0) (hleft₁ : ∀ r ≤ R,θ₁ r=0)
    (hright₀ : ∀ r ≥ A₀,θ₀ r=a₀) (hright₁ : ∀ r ≥ A₁,θ₁ r=a₁)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1) ≤ R)
    (he : 0 < e)
    (hγ₀ : 0 < 2*a₀+γ) (hγ₀' : 2*a₀+γ < Real.pi)
    (hγ₁ : 0 < 2*a₁+γ) (hγ₁' : 2*a₁+γ < Real.pi)
    (hangle : ∀ r ≥ R,|θ₀ r-θ₁ r| < 2*Real.pi)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3, continuumMomentRay θ₀ ‖x‖≠continuumMomentRay θ₁ ‖x‖ → g x=0) :
    let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
    let hQ : ∀ a,4*‖mol.position a‖+1 ≤ R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let Aθ₀ := mol.continuumContourOperator W θ₀ hθ₀ E R T₀ hR hT₀ hQ hτ₀
    let Aθ₁ := mol.continuumContourOperator W θ₁ hθ₁ E R T₁ hR hT₁ hQ hτ₁
    IsUnit Aθ₀ → IsUnit Aθ₁ ∧
    ∀ᵐ x : R3,continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖ →
      continuumL2FormSolution Aθ₀ (continuumSlopeWeightedSource θ₀ hθ₀ T₀ hT₀ hτ₀ g) x =
      continuumL2FormSolution Aθ₁ (continuumSlopeWeightedSource θ₁ hθ₁ T₁ hT₁ hτ₁ g) x := by
  intro E hQ Aθ₀ Aθ₁ hU
  let T := max T₀ T₁
  have hT : 0 ≤ T := hT₀.trans (le_max_left _ _)
  let B := 1+T+B₀+B₁
  have hBp : 0 < B := by unfold B; positivity
  have hTB : T ≤ B := by unfold B;linarith
  have hB₀' (r : ℝ) : |θ₀ r| ≤ B := (hθB₀ r).trans (by unfold B;linarith)
  have hB₁' (r : ℝ) : |θ₁ r| ≤ B := (hθB₁ r).trans (by unfold B;linarith)
  have hτ₀' (r : ℝ) : |r*deriv θ₀ r| ≤ T := (hτ₀ r).trans (le_max_left _ _)
  have hτ₁' (r : ℝ) : |r*deriv θ₁ r| ≤ T := (hτ₁ r).trans (le_max_right _ _)
  let d := 1/(4*B)
  have hd : 0 < d := by unfold d;positivity
  have hdB : d*B ≤ 1/4 := by unfold d;field_simp;exact le_rfl
  have hEq₀ : Aθ₀=mol.continuumContourOperator W θ₀ hθ₀ E R T hR hT hQ hτ₀' :=
    mol.continuumContourOperator_bound_irrel W hW θ₀ hθ₀ E R T₀ T hR hT₀ hT hQ hτ₀ hτ₀'
  have hEq₁ : Aθ₁=mol.continuumContourOperator W θ₁ hθ₁ E R T hR hT hQ hτ₁' :=
    mol.continuumContourOperator_bound_irrel W hW θ₁ hθ₁ E R T₁ T hR hT₁ hT hQ hτ₁ hτ₁'
  have hs₀ := continuumSlopeWeightedSource_bound_irrel θ₀ hθ₀ T₀ T hT₀ hT hτ₀ hτ₀' g
  have hs₁ := continuumSlopeWeightedSource_bound_irrel θ₁ hθ₁ T₁ T hT₁ hT hτ₁ hτ₁' g
  rw [hEq₀,hEq₁,hs₀,hs₁]
  exact mol.continuumContour_compare_common_source hLC W Cpot hCpot hW hWkin θ₀ θ₁ hθ₀ hθ₁
      R A₀ A₁ d B a₀ a₁ (Real.pi/2) γ e T hT hR hRA₀ hRA₁ hd hTB hdB he hN hleft₀ hleft₁ hright₀ hright₁
      hB₀' hB₁' hτ₀' hτ₁' (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      hγ₀ hγ₀' hγ₁ hγ₁' hangle g hg (hEq₀ ▸ hU)

theorem continuumSlopeWeightedSource_eq_inner (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (R T : ℝ)
    (hT : 0 ≤ T) (hτ : ∀ r,|r*deriv θ r| ≤ T) (hleft : ∀ r ≤ R,θ r=0)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3, R < ‖x‖ → g x=0) :
    continuumSlopeWeightedSource θ hθ T hT hτ g=g := by
  apply Lp.ext
  filter_upwards [continuumSlopeWeightedSource_ae θ hθ T hT hτ g,hg] with x hx hG
  rw [hx]
  by_cases hr : R < ‖x‖
  · rw [hG hr,mul_zero]
  · rw [continuumPhysicalSlope_inner θ hθ R hleft _ (le_of_not_gt hr),one_mul]

end MolecularGround
