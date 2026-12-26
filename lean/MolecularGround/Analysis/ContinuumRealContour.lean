module

public import MolecularGround.Analysis.ContinuumContourEnergyFamily

/-! Exact zero-deformation specialization of the physical bounded contour form. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPhysicalContourCoefficients_zero (mol : Molecule) (E : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T) (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (i j : ContinuumJetIndex) (x : R3) :
    (mol.continuumPhysicalContourCoefficients (fun _ => 0) (fun _ => 0)
      measurable_const measurable_const E R T hR hT hQ (fun _ => by simpa using hT)).value i j x=0 := by
  unfold Molecule.continuumPhysicalContourCoefficients
  dsimp
  split
  · rename_i hx
    have hr : 0<‖x‖ := hR.trans_le hx
    have hr' : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hrad : continuumContourRadialDifference 0 0=0 := by
      simp [continuumContourRadialDifference,continuumContourQP]
    have hang : continuumContourAngularDifference ‖x‖ 0 0=0 := by
      simp [continuumContourAngularDifference,continuumContourQP,continuumContourQ]
      field_simp <;> ring
    have hpot : mol.continuumContourPotentialDifference (continuumDirection x) ‖x‖ 0 0 E=0 := by
      simp [Molecule.continuumContourPotentialDifference,continuumContourQP,continuumContourQ]
    unfold Molecule.continuumPhysicalContourRaw
    simp only [hrad,hang,hpot]
    cases i <;> cases j <;> simp [continuumContourDifferenceMatrix]
  · rfl

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumCoefficientOperator_zero
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (A : ContinuumBoundedCoefficients) (hA : ∀ i j x, A.value i j x=0) :
    continuumCoefficientOperator J A=0 := by
  have hm (i j : ContinuumJetIndex) : A.multiplier i j=0 := by
    ext1 f
    apply Lp.ext
    filter_upwards [continuumBoundedMultiplier_ae (A.value i j) (A.bound i j) (A.nonneg i j)
      (A.measurable i j) (A.norm_le i j) f,Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx hzero
    change (A.multiplier i j f) x=A.value i j x*f x at hx
    change (A.multiplier i j f) x=(0:ContinuumL2) x
    rw [hx,hA,hzero]
    simp
  unfold continuumCoefficientOperator
  simp [hm]

theorem continuumTotalContourForm_zero
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (E : ℂ) (R T : ℝ) (hR : 0<R) (hT : 0≤T)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) :
    continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients (fun _ => 0) (fun _ => 0)
      measurable_const measurable_const E R T hR hT hQ (fun _ => by simpa using hT)) =
    continuumRealCoulombForm J W E := by
  unfold continuumTotalContourForm
  rw [continuumCoefficientOperator_zero J _
    (continuumPhysicalContourCoefficients_zero mol E R T hR hT hQ),add_zero]

end Generic
end MolecularGround
