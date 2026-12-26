module

public import MolecularGround.Analysis.ContinuumPhysicalForm

/-! Exact affine energy dependence of the assembled physical contour form.
This supplies analyticity in E without assuming a resolvent theorem. -/

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

def continuumContourMassCorrection (θ τ : ℝ → ℝ) (hθ : Measurable θ) (hτm : Measurable τ)
    (R T : ℝ) (hT : 0≤T) (hτ : ∀ r, |τ r|≤T) : ContinuumBoundedCoefficients where
  value i j x := if i=none ∧ j=none ∧ R≤‖x‖ then continuumContourQP (θ ‖x‖) (τ ‖x‖)-1 else 0
  bound _ _ := 2+T
  nonneg _ _ := by linarith
  measurable i j := by
    apply Measurable.ite
    · by_cases hi : i=none <;> by_cases hj : j=none
      all_goals simp [hi,hj,measurableSet_le measurable_const continuous_norm.measurable]
    · unfold continuumContourQP
      fun_prop
    · exact measurable_const
  norm_le i j x := by
    split
    · have h := (continuumContourQP_norm (θ ‖x‖) (τ ‖x‖)).2
      have hh := norm_sub_le (continuumContourQP (θ ‖x‖) (τ ‖x‖)) 1
      rw [norm_one] at hh
      linarith [hτ ‖x‖]
    · rw [norm_zero]; linarith

theorem continuumPhysicalContourCoefficients_energy (mol : Molecule) (θ τ : ℝ → ℝ)
    (hθ : Measurable θ) (hτm : Measurable τ) (E : ℂ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T)
    (hQ : ∀ a,4*‖mol.position a‖+1 ≤ R) (hτ : ∀ r, |τ r| ≤ T)
    (i j : ContinuumJetIndex) (x : R3) :
    (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ).value i j x =
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm 0 R T hR hT hQ hτ).value i j x -
      E*(continuumContourMassCorrection θ τ hθ hτm R T hT hτ).value i j x := by
  unfold Molecule.continuumPhysicalContourCoefficients continuumContourMassCorrection
  dsimp
  by_cases hx : R≤‖x‖
  · simp only [hx,if_true,and_true]
    cases i <;> cases j
    all_goals simp [Molecule.continuumPhysicalContourRaw,continuumContourDifferenceMatrix,
      Molecule.continuumContourPotentialDifference] <;> ring
  · simp [hx]

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumCoefficientOperator_energy
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (A A₀ M : ContinuumBoundedCoefficients) (E : ℂ)
    (h : ∀ i j x, A.value i j x=A₀.value i j x-E*M.value i j x) :
    continuumCoefficientOperator J A=continuumCoefficientOperator J A₀ -
      E • continuumCoefficientOperator J M := by
  have hm (i j : ContinuumJetIndex) : A.multiplier i j = A₀.multiplier i j-E • M.multiplier i j := by
    ext1 f
    apply Lp.ext
    filter_upwards [continuumBoundedMultiplier_ae (A.value i j) (A.bound i j) (A.nonneg i j)
        (A.measurable i j) (A.norm_le i j) f,
      continuumBoundedMultiplier_ae (A₀.value i j) (A₀.bound i j) (A₀.nonneg i j)
        (A₀.measurable i j) (A₀.norm_le i j) f,
      continuumBoundedMultiplier_ae (M.value i j) (M.bound i j) (M.nonneg i j)
        (M.measurable i j) (M.norm_le i j) f,
      Lp.coeFn_sub (A₀.multiplier i j f) (E • M.multiplier i j f),
      Lp.coeFn_smul E (M.multiplier i j f)] with x h1 h2 h3 hsub hsmul
    change (A.multiplier i j f) x = A.value i j x*f x at h1
    change (A₀.multiplier i j f) x = A₀.value i j x*f x at h2
    change (M.multiplier i j f) x = M.value i j x*f x at h3
    change (A.multiplier i j f) x = (A₀.multiplier i j f-E • M.multiplier i j f) x
    change (A₀.multiplier i j f-E • M.multiplier i j f) x = (A₀.multiplier i j f) x-(E • M.multiplier i j f) x at hsub
    change (E • M.multiplier i j f) x=E • (M.multiplier i j f) x at hsmul
    rw [hsub,hsmul,h1,h2,h3,h i j x]
    simp [smul_eq_mul]
    ring
  unfold continuumCoefficientOperator
  simp only [hm,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,
    Finset.sum_sub_distrib,← Finset.smul_sum]

theorem continuumTotalContourForm_energy
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (A A₀ M : ContinuumBoundedCoefficients) (E : ℂ)
    (h : ∀ i j x, A.value i j x=A₀.value i j x-E*M.value i j x) :
    continuumTotalContourForm J W E A=continuumTotalContourForm J W 0 A₀ -
      E • (((J none).adjoint ∘L J none)+continuumCoefficientOperator J M) := by
  unfold continuumTotalContourForm continuumRealCoulombForm
  rw [continuumCoefficientOperator_energy J A A₀ M E h]
  simp only [zero_smul,sub_zero,smul_add]
  abel


/-- The physical coefficient family is analytic in the energy everywhere;
the varying norm witnesses do not affect the L² multipliers. -/
theorem continuumPhysicalTotalForm_analyticAt
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (θ τ : ℝ → ℝ)
    (hθ : Measurable θ) (hτm : Measurable τ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T)
    (hQ : ∀ a,4*‖mol.position a‖+1 ≤ R) (hτ : ∀ r, |τ r| ≤ T)
    (z : ℂ) :
    AnalyticAt ℂ (fun E => continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ)) z := by
  let A₀ := mol.continuumPhysicalContourCoefficients θ τ hθ hτm 0 R T hR hT hQ hτ
  let M := continuumContourMassCorrection θ τ hθ hτm R T hT hτ
  have heq : (fun E => continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ)) =
      fun E => continuumTotalContourForm J W 0 A₀ -
        E • (((J none).adjoint ∘L J none)+continuumCoefficientOperator J M) := by
    funext E
    exact continuumTotalContourForm_energy J W _ A₀ M E
      (continuumPhysicalContourCoefficients_energy mol θ τ hθ hτm E R T hR hT hQ hτ)
  rw [heq]
  fun_prop

end Generic
end MolecularGround
