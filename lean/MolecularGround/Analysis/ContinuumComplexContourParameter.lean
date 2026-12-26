module

public import MolecularGround.Analysis.ContinuumPhysicalContourCoefficients

open Complex MeasureTheory Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- The affine interpolation of the two real radial profiles is extended
complex-analytically in the interpolation parameter. -/
def continuumAffineProfileComplex (f g : ℝ→ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  (f r:ℂ)+z*((g r-f r:ℝ):ℂ)

def continuumComplexContourQ (r : ℝ) (θ : ℂ) : ℂ := (r:ℂ)*Complex.exp (θ*Complex.I)
def continuumComplexContourQP (θ τ : ℂ) : ℂ := Complex.exp (θ*Complex.I)*(1+Complex.I*τ)

def Molecule.continuumComplexContourRaw (mol : Molecule) (θ τ : ℝ→ℂ) (E : ℂ)
    (i j : ContinuumJetIndex) (x : R3) : ℂ :=
  continuumContourDifferenceMatrix
    (1/(2*continuumComplexContourQP (θ ‖x‖) (τ ‖x‖))-1/2)
    (continuumComplexContourQP (θ ‖x‖) (τ ‖x‖)*(‖x‖:ℂ)^2/(2*(continuumComplexContourQ ‖x‖ (θ ‖x‖))^2)-1/2)
    (continuumComplexContourQP (θ ‖x‖) (τ ‖x‖)*(mol.continuumRadialPotential (continuumDirection x) (continuumComplexContourQ ‖x‖ (θ ‖x‖))-E)-
      (mol.continuumRadialPotential (continuumDirection x) (‖x‖:ℂ)-E)) ‖x‖ (continuumDirection x) i j

theorem Molecule.continuumComplexContourRaw_real (mol : Molecule) (θ τ : ℝ→ℝ) (E : ℂ)
    (i j : ContinuumJetIndex) (x : R3) :
    mol.continuumComplexContourRaw (fun r => (θ r:ℂ)) (fun r => (τ r:ℂ)) E i j x=mol.continuumPhysicalContourRaw θ τ E i j x := rfl

theorem Molecule.continuumComplexContourRaw_measurable (mol : Molecule) (θ τ : ℝ→ℂ)
    (hθ : Measurable θ) (hτ : Measurable τ) (E : ℂ) (i j : ContinuumJetIndex) :
    Measurable (mol.continuumComplexContourRaw θ τ E i j) := by
  unfold Molecule.continuumComplexContourRaw continuumContourDifferenceMatrix continuumComplexContourQ continuumComplexContourQP
    Molecule.continuumRadialPotential continuumRadialInverseDistance continuumRadialDisplacement continuumReciprocalSqrt continuumDirection
  cases i <;> cases j <;> simp only <;> fun_prop

theorem continuumAffineProfileComplex_differentiable (f g : ℝ→ℝ) (r : ℝ) :
    Differentiable ℂ (fun z => continuumAffineProfileComplex f g z r) := by
  unfold continuumAffineProfileComplex
  fun_prop

theorem continuumAffineProfileComplex_real (f g : ℝ→ℝ) (t r : ℝ) :
    continuumAffineProfileComplex f g (t:ℂ) r=((f r+t*(g r-f r):ℝ):ℂ) := by
  unfold continuumAffineProfileComplex
  push_cast
  ring

theorem continuumAffineProfileComplex_increment (f g : ℝ→ℝ) (z : ℂ) (t r : ℝ) :
    continuumAffineProfileComplex f g z r-continuumAffineProfileComplex f g (t:ℂ) r=(z-(t:ℂ))*((g r-f r:ℝ):ℂ) := by
  unfold continuumAffineProfileComplex
  ring

theorem continuumComplexContourQ_nonzero {r : ℝ} (hr : r≠0) (θ : ℂ) :
    continuumComplexContourQ r θ≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)

theorem continuumComplexContourQ_norm (r : ℝ) (hr : 0≤r) (θ : ℂ) :
    ‖continuumComplexContourQ r θ‖=r*Real.exp (-θ.im) := by
  simp [continuumComplexContourQ,Complex.norm_real,Real.norm_of_nonneg hr,Complex.norm_exp,Complex.mul_re]

theorem continuumComplexContourQP_norm (θ τ : ℂ) :
    ‖continuumComplexContourQP θ τ‖=Real.exp (-θ.im)*‖1+Complex.I*τ‖ := by
  simp [continuumComplexContourQP,Complex.norm_exp,Complex.mul_re]

/-- On a uniform complex parameter disk, the deformation remains in the
already verified exterior Coulomb domain and the radial slope never vanishes. -/
theorem continuumComplexContourParameter_geometry (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ→ℝ)
    (t r R B d : ℝ) (hR : 0<R) (hr : R≤r) (hB : 0≤B) (hd : 0<d)
    (hθ : |θ₁ r-θ₀ r|≤B) (hτ : |τ₁ r-τ₀ r|≤B) (hdB : d*B≤1/4)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (z : ℂ) (hz : ‖z-(t:ℂ)‖≤d) :
    let θ := continuumAffineProfileComplex θ₀ θ₁ z r
    let τ := continuumAffineProfileComplex τ₀ τ₁ z r
    let θt := continuumAffineProfileComplex θ₀ θ₁ (t:ℂ) r
    let τt := continuumAffineProfileComplex τ₀ τ₁ (t:ℂ) r
    |θ.im|≤1/4 ∧ ‖τ-τt‖≤1/4 ∧
    (∀ a,4*‖mol.position a‖+1≤‖continuumComplexContourQ r θ‖) ∧
    Real.exp (-1/4)*(3/4)≤‖continuumComplexContourQP θ τ‖ := by
  intro θ τ θt τt
  have hrp := hR.trans_le hr
  have hθI : θt.im=0 := by dsimp [θt];rw [continuumAffineProfileComplex_real];simp
  have hτI : τt.im=0 := by dsimp [τt];rw [continuumAffineProfileComplex_real];simp
  have hθdiff : ‖θ-θt‖≤1/4 := by
    dsimp [θ,θt]
    rw [continuumAffineProfileComplex_increment,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hz hθ (abs_nonneg _) hd.le).trans hdB
  have hτdiff : ‖τ-τt‖≤1/4 := by
    dsimp [τ,τt]
    rw [continuumAffineProfileComplex_increment,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hz hτ (abs_nonneg _) hd.le).trans hdB
  have hθim := Complex.abs_im_le_norm (θ-θt)
  rw [Complex.sub_im,hθI,sub_zero] at hθim
  have hi := hθim.trans hθdiff
  have hExp : Real.exp (-1/4)≤Real.exp (-θ.im) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hi).2])
  refine ⟨hi,hτdiff,fun a=>?_,?_⟩
  · rw [continuumComplexContourQ_norm r hrp.le]
    have hn := (hN a).trans hr
    have hp := Real.exp_pos (1/4)
    have hh : 4*‖mol.position a‖+1≤r/Real.exp (1/4) := (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hn)
    rw [div_eq_mul_inv,←Real.exp_neg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (show Real.exp (-(1/4))≤Real.exp (-θ.im) by convert hExp using 2;ring) hrp.le)
  · have h₀ : 1≤‖1+Complex.I*τt‖ := by
      have hh := Complex.abs_re_le_norm (1+Complex.I*τt)
      simpa [Complex.add_re,Complex.mul_re,hτI] using hh
    have hh := norm_sub_le (1+Complex.I*τt) (1+Complex.I*τ)
    have hd' : ‖(1+Complex.I*τt)-(1+Complex.I*τ)‖≤1/4 := by
      rw [show (1+Complex.I*τt)-(1+Complex.I*τ)= -(Complex.I*(τ-τt)) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul]
      exact hτdiff
    have hTri := norm_add_le (1+Complex.I*τ) ((1+Complex.I*τt)-(1+Complex.I*τ))
    rw [add_sub_cancel] at hTri
    have hSlope : 3/4≤‖1+Complex.I*τ‖ := by linarith
    rw [continuumComplexContourQP_norm]
    exact mul_le_mul hExp hSlope (by norm_num) (Real.exp_nonneg _)

/-- Pointwise holomorphy of each exterior contour matrix entry on
the same complex interpolation disk. -/
theorem Molecule.continuumComplexContourRaw_differentiableAt (mol : Molecule)
    (θ₀ θ₁ τ₀ τ₁ : ℝ→ℝ) (E : ℂ) (i j : ContinuumJetIndex) (x : R3)
    (hX : x≠0) (z : ℂ)
    (hQ : ∀ a,4*‖mol.position a‖+1≤‖continuumComplexContourQ ‖x‖ (continuumAffineProfileComplex θ₀ θ₁ z ‖x‖)‖)
    (hQP : continuumComplexContourQP (continuumAffineProfileComplex θ₀ θ₁ z ‖x‖) (continuumAffineProfileComplex τ₀ τ₁ z ‖x‖)≠0) :
    DifferentiableAt ℂ (fun w => mol.continuumComplexContourRaw (continuumAffineProfileComplex θ₀ θ₁ w)
      (continuumAffineProfileComplex τ₀ τ₁ w) E i j x) z := by
  let θ := fun w => continuumAffineProfileComplex θ₀ θ₁ w ‖x‖
  let τ := fun w => continuumAffineProfileComplex τ₀ τ₁ w ‖x‖
  let q := fun w => continuumComplexContourQ ‖x‖ (θ w)
  let p := fun w => continuumComplexContourQP (θ w) (τ w)
  have hθd : DifferentiableAt ℂ θ z := (continuumAffineProfileComplex_differentiable θ₀ θ₁ _).differentiableAt
  have hτd : DifferentiableAt ℂ τ z := (continuumAffineProfileComplex_differentiable τ₀ τ₁ _).differentiableAt
  have hqd : DifferentiableAt ℂ q z := by unfold q continuumComplexContourQ;fun_prop
  have hpd : DifferentiableAt ℂ p z := by unfold p continuumComplexContourQP;fun_prop
  have hq0 : q z≠0 := continuumComplexContourQ_nonzero (norm_ne_zero_iff.2 hX) _
  have hp0 : p z≠0 := hQP
  have hP := (mol.continuumRadialPotential_differentiableAt (continuumDirection x) (continuumDirection_norm x hX) (q z) hQ).comp z hqd
  change DifferentiableAt ℂ (fun w => continuumContourDifferenceMatrix (1/(2*p w)-1/2)
    (p w*(‖x‖:ℂ)^2/(2*(q w)^2)-1/2) (p w*(mol.continuumRadialPotential (continuumDirection x) (q w)-E)-
    (mol.continuumRadialPotential (continuumDirection x) (‖x‖:ℂ)-E)) ‖x‖ (continuumDirection x) i j) z
  unfold continuumContourDifferenceMatrix
  cases i <;> cases j <;> simp only <;> fun_prop (disch := first | exact hq0 | exact hp0 | exact mul_ne_zero (by norm_num) hp0 | exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0) | positivity | exact norm_ne_zero_iff.2 hX)

end MolecularGround
