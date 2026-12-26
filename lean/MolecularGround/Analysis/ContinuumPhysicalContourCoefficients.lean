module

public import MolecularGround.Analysis.ContinuumSobolevCoefficientForm
public import MolecularGround.Analysis.ContinuumContourScalars

/-! Measurable bounded Cartesian coefficients of the complex exterior
contour correction. The correction is exactly zero on the real interior
R≤R0, so the singular interior Coulomb form is not altered. -/

open MeasureTheory Set
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

def continuumDirection (x : R3) : R3 := ‖x‖⁻¹ • x

theorem continuumDirection_norm (x : R3) (hx : x ≠ 0) : ‖continuumDirection x‖=1 := by
  rw [continuumDirection,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem continuumDirection_norm_le (x : R3) : ‖continuumDirection x‖≤1 := by
  by_cases hx : x=0
  · simp [hx,continuumDirection]
  · rw [continuumDirection_norm x hx]

theorem continuumDirection_coord_norm_le (x : R3) (i : Fin 3) :
    ‖(continuumDirection x i : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (continuumDirection x) i).trans (continuumDirection_norm_le x)

def Molecule.continuumPhysicalContourRaw (mol : Molecule) (θ τ : ℝ → ℝ) (E : ℂ)
    (i j : ContinuumJetIndex) (x : R3) : ℂ :=
  continuumContourDifferenceMatrix
    (continuumContourRadialDifference (θ ‖x‖) (τ ‖x‖))
    (continuumContourAngularDifference ‖x‖ (θ ‖x‖) (τ ‖x‖))
    (mol.continuumContourPotentialDifference (continuumDirection x) ‖x‖ (θ ‖x‖) (τ ‖x‖) E)
    ‖x‖ (continuumDirection x) i j

theorem Molecule.continuumPhysicalContourRaw_measurable (mol : Molecule) (θ τ : ℝ → ℝ)
    (hθ : Measurable θ) (hτ : Measurable τ) (E : ℂ) (i j : ContinuumJetIndex) :
    Measurable (mol.continuumPhysicalContourRaw θ τ E i j) := by
  unfold Molecule.continuumPhysicalContourRaw continuumContourDifferenceMatrix
    continuumContourRadialDifference continuumContourAngularDifference
    Molecule.continuumContourPotentialDifference continuumContourQ continuumContourQP
    Molecule.continuumRadialPotential continuumRadialInverseDistance continuumRadialDisplacement
    continuumReciprocalSqrt continuumDirection
  cases i <;> cases j <;> simp only <;> fun_prop

/-- A single uniform matrix-entry bound, with explicit positive radius and
maximum slope, containing all three physical coefficient bounds. -/
def Molecule.continuumContourMatrixBound (mol : Molecule) (R T : ℝ) (E : ℂ) : ℝ :=
  1/R^2 + (2+T)*((∑ a, mol.charge a)/R+
    (∑ a,6*mol.charge a*‖mol.position a‖)/R^2+‖E‖) + 1/R + 1+2*(1+T/2)

theorem Molecule.continuumContourMatrixBound_nonneg (mol : Molecule) (R T : ℝ) (E : ℂ)
    (hR : 0 < R) (hT : 0 ≤ T) :
    0 ≤ mol.continuumContourMatrixBound R T E := by
  unfold Molecule.continuumContourMatrixBound
  have hZ : 0 ≤ ∑ a, mol.charge a := Finset.sum_nonneg fun a _ => (mol.charge_pos a).le
  have hC : 0 ≤ ∑ a, 6*mol.charge a*‖mol.position a‖ := Finset.sum_nonneg fun a _ => by
    have h := (mol.charge_pos a).le
    positivity
  positivity

theorem Molecule.continuumPhysicalContourRaw_bound (mol : Molecule) (θ τ : ℝ → ℝ)
    (E : ℂ) (R T : ℝ) (hR : 0 < R) (hT : 0 ≤ T)
    (hQ : ∀ a,4*‖mol.position a‖+1 ≤ R) (hτ : ∀ r, |τ r| ≤ T)
    (i j : ContinuumJetIndex) (x : R3) (hx : R ≤ ‖x‖) :
    ‖mol.continuumPhysicalContourRaw θ τ E i j x‖ ≤ mol.continuumContourMatrixBound R T E := by
  let r := ‖x‖
  let dir := continuumDirection x
  let Rad := continuumContourRadialDifference (θ r) (τ r)
  let Ang := continuumContourAngularDifference r (θ r) (τ r)
  let Pot := mol.continuumContourPotentialDifference dir r (θ r) (τ r) E
  let V := (2+T)*((∑ a, mol.charge a)/R+
    (∑ a,6*mol.charge a*‖mol.position a‖)/R^2+‖E‖)
  have hr : 0 < r := hR.trans_le hx
  have hdir : ‖dir‖=1 := continuumDirection_norm x (norm_pos_iff.1 hr)
  have hrad : ‖Rad‖≤1 := continuumContourRadialDifference_bound _ _
  have hang : ‖Ang‖≤1+T/2 := (continuumContourAngularDifference_bound r (θ r) (τ r) hr).trans
     (by linarith [hτ r])
  have hpot : ‖Pot‖≤V := mol.continuumContourPotentialDifference_bound dir hdir r (θ r) (τ r)
    R T E hR hx hT (hτ r) hQ
  have hV : 0 ≤ V := (norm_nonneg _).trans hpot
  have hdirC (k : Fin 3) : ‖(dir k:ℂ)‖≤1 := continuumDirection_coord_norm_le x k
  have hrinv : 1/r ≤ 1/R := one_div_le_one_div_of_le hR hx
  have hrpowinv : 1/r^2 ≤ 1/R^2 := one_div_le_one_div_of_le (sq_pos_of_pos hR) (by gcongr)
  have hRinv : 0 ≤ 1/R := by positivity
  have hRpowinv : 0 ≤ 1/R^2 := by positivity
  change ‖continuumContourDifferenceMatrix Rad Ang Pot r dir i j‖ ≤ 1/R^2+V+1/R+1+2*(1+T/2)
  cases i with
  | none =>
    cases j with
    | none =>
      unfold continuumContourDifferenceMatrix
      have h := norm_add_le (Rad/(r:ℂ)^2) Pot
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le] at h
      have hrad' := div_le_div_of_nonneg_right hrad (sq_nonneg r)
      linarith
    | some j =>
      unfold continuumContourDifferenceMatrix
      simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
      have hh : ‖Rad‖*‖(dir j:ℂ)‖≤1 := by simpa using mul_le_mul hrad (hdirC j) (norm_nonneg _) (by norm_num)
      have h := div_le_div_of_nonneg_right hh hr.le
      simp only [Complex.norm_real] at h
      linarith
  | some i =>
    cases j with
    | none =>
      unfold continuumContourDifferenceMatrix
      simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
      have hh : ‖Rad‖*‖(dir i:ℂ)‖≤1 := by simpa using mul_le_mul hrad (hdirC i) (norm_nonneg _) (by norm_num)
      have h := div_le_div_of_nonneg_right hh hr.le
      simp only [Complex.norm_real] at h
      linarith
    | some j =>
      unfold continuumContourDifferenceMatrix
      have hh := norm_add_le (Rad*(dir i:ℂ)*(dir j:ℂ))
        (Ang*((if i=j then 1 else 0)-(dir i:ℂ)*(dir j:ℂ)))
      have hab : ‖(dir i:ℂ)*(dir j:ℂ)‖≤1 := by
        rw [norm_mul]
        simpa using mul_le_mul (hdirC i) (hdirC j) (norm_nonneg _) (by norm_num)
      have hfirst : ‖Rad*(dir i:ℂ)*(dir j:ℂ)‖≤1 := by
        rw [mul_assoc,norm_mul]
        simpa using mul_le_mul hrad hab (norm_nonneg _) (by norm_num)
      have hδ : ‖(if i=j then (1:ℂ) else 0)‖≤1 := by split <;> simp
      have htan : ‖(if i=j then (1:ℂ) else 0)-(dir i:ℂ)*(dir j:ℂ)‖≤2 :=
        (norm_sub_le _ _).trans (by linarith)
      have hsecond : ‖Ang*((if i=j then 1 else 0)-(dir i:ℂ)*(dir j:ℂ))‖≤2*(1+T/2) := by
        rw [norm_mul,mul_comm 2]
        exact mul_le_mul hang htan (norm_nonneg _) (by linarith)
      linarith

/-- The measurable coefficient matrix, exterior-corrected and identically zero
on the interior. The same parameter may be used at each radius to assemble the
bounded Sobolev form term. -/
def Molecule.continuumPhysicalContourCoefficients (mol : Molecule) (θ τ : ℝ → ℝ)
    (hθ : Measurable θ) (hτm : Measurable τ) (E : ℂ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T)
    (hQ : ∀ a,4*‖mol.position a‖+1 ≤ R) (hτ : ∀ r, |τ r| ≤ T) :
    ContinuumBoundedCoefficients where
  value i j x := if R ≤ ‖x‖ then mol.continuumPhysicalContourRaw θ τ E i j x else 0
  bound _ _ := mol.continuumContourMatrixBound R T E
  nonneg _ _ := mol.continuumContourMatrixBound_nonneg R T E hR hT
  measurable i j := (mol.continuumPhysicalContourRaw_measurable θ τ hθ hτm E i j).ite
    (measurableSet_le measurable_const continuous_norm.measurable) measurable_const
  norm_le i j x := by
    split
    · exact mol.continuumPhysicalContourRaw_bound θ τ E R T hR hT hQ hτ i j x ‹_›
    · simpa using mol.continuumContourMatrixBound_nonneg R T E hR hT

end MolecularGround
