module
public import MolecularGround.Analysis.ContinuumMovingInnerBound
public import MolecularGround.Analysis.ContinuumMatrixZeroContour
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumCoefficientOperator_congr_value
    (J : ContinuumJetIndex → ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (A B : ContinuumBoundedCoefficients) (h : ∀ i j x,A.value i j x=B.value i j x) :
    continuumCoefficientOperator J A=continuumCoefficientOperator J B := by
  have he (i j : ContinuumJetIndex) : A.multiplier i j=B.multiplier i j := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [continuumBoundedMultiplier_ae (A.value i j) (A.bound i j) (A.nonneg i j)
        (A.measurable i j) (A.norm_le i j) f,
      continuumBoundedMultiplier_ae (B.value i j) (B.bound i j) (B.nonneg i j)
        (B.measurable i j) (B.norm_le i j) f] with x hx hy
    change (A.multiplier i j f) x=A.value i j x*f x at hx
    change (B.multiplier i j f) x=B.value i j x*f x at hy
    rw [hx,hy,h i j x]
  unfold continuumCoefficientOperator
  simp only [he]

theorem Molecule.continuumContourOperator_radius_irrel (mol : Molecule)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ) (R R' T : ℝ)
    (hR : 0 < R) (hR' : R ≤ R') (hT : 0 ≤ T)
    (hQ : ∀ a,4*‖mol.position a‖+1 ≤ R)
    (hQ' : ∀ a,4*‖mol.position a‖+1 ≤ R')
    (hτ : ∀ r,|r*deriv θ r| ≤ T) (hflat : ∀ r ≤ R',θ r=0) :
    mol.continuumContourOperator W θ hθ E R T hR hT hQ hτ =
      mol.continuumContourOperator W θ hθ E R' T (hR.trans_le hR') hT hQ' hτ := by
  unfold Molecule.continuumContourOperator continuumTotalContourForm
  congr 1
  apply continuumCoefficientOperator_congr_value
  intro i j x
  unfold Molecule.continuumPhysicalContourCoefficients
  dsimp
  by_cases hr : R' ≤ ‖x‖
  · simp [hr,hR'.trans hr]
  by_cases hx : R ≤ ‖x‖
  · rw [if_pos hx,if_neg hr]
    have hθ0 := hflat ‖x‖ (le_of_lt (lt_of_not_ge hr))
    have hd := continuumDeriv_flat_left θ hθ R' 0 ‖x‖ hflat (le_of_lt (lt_of_not_ge hr))
    have hzero := continuumPhysicalContourCoefficients_zero mol E R T hR hT hQ i j x
    unfold Molecule.continuumPhysicalContourCoefficients at hzero
    dsimp at hzero
    rw [if_pos hx] at hzero
    simpa [Molecule.continuumPhysicalContourRaw,hθ0,hd] using hzero
  · simp [hx,hr]

end MolecularGround
