module

public import MolecularGround.Analysis.ContinuumContourCartesianAlgebra

/-! Physical exterior contour-minus-real coefficient bounds. The exact
radial branch of the molecular Coulomb potential is used, and no exterior
singularity is inserted. -/

open Complex
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

def continuumContourQ (r θ : ℝ) : ℂ := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
def continuumContourQP (θ τ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)*(1+Complex.I*(τ:ℂ))

def continuumContourRadialDifference (θ τ : ℝ) : ℂ :=
  1/(2*continuumContourQP θ τ)-1/2

def continuumContourAngularDifference (r θ τ : ℝ) : ℂ :=
  continuumContourQP θ τ*(r:ℂ)^2/(2*(continuumContourQ r θ)^2)-1/2

def Molecule.continuumContourPotentialDifference (mol : Molecule) (dir : R3)
    (r θ τ : ℝ) (E : ℂ) : ℂ :=
  continuumContourQP θ τ*(mol.continuumRadialPotential dir (continuumContourQ r θ)-E) -
    (mol.continuumRadialPotential dir (r:ℂ)-E)

theorem continuumContourQP_norm (θ τ : ℝ) :
    1 ≤ ‖continuumContourQP θ τ‖ ∧ ‖continuumContourQP θ τ‖ ≤ 1+|τ| := by
  have hrot : ‖Complex.exp ((θ:ℂ)*Complex.I)‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
  rw [continuumContourQP,norm_mul,hrot,one_mul]
  constructor
  · simpa [Complex.add_re,Complex.mul_re] using Complex.abs_re_le_norm (1+Complex.I*(τ:ℂ))
  · have h := norm_add_le (1:ℂ) (Complex.I*(τ:ℂ))
    simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using h

theorem continuumContourRadialDifference_bound (θ τ : ℝ) :
    ‖continuumContourRadialDifference θ τ‖ ≤ 1 := by
  have h := (continuumContourQP_norm θ τ).1
  have h' : (2:ℝ) ≤ ‖2*continuumContourQP θ τ‖ := by rw [norm_mul,norm_ofNat]; linarith
  have h'' : ‖1/(2*continuumContourQP θ τ)‖ ≤ 1/2 := by
    rw [norm_div,norm_one]
    exact one_div_le_one_div_of_le (by norm_num) h'
  have he := norm_sub_le (1/(2*continuumContourQP θ τ)) (1/2:ℂ)
  rw [continuumContourRadialDifference]
  have hn : ‖(1/2:ℂ)‖ = (1:ℝ)/2 := by norm_num [norm_div]
  rw [hn] at he
  linarith

theorem continuumContourAngularDifference_bound (r θ τ : ℝ) (hr : 0 < r) :
    ‖continuumContourAngularDifference r θ τ‖ ≤ 1+|τ|/2 := by
  have hq : ‖continuumContourQ r θ‖=r := by
    simp [continuumContourQ,Complex.norm_exp,Complex.mul_re,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have he : ‖continuumContourQP θ τ*(r:ℂ)^2/(2*(continuumContourQ r θ)^2)‖ =
      ‖continuumContourQP θ τ‖/2 := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,norm_mul,norm_ofNat,norm_pow,hq]
    field_simp
  have hh := norm_sub_le (continuumContourQP θ τ*(r:ℂ)^2/(2*(continuumContourQ r θ)^2)) (1/2:ℂ)
  rw [continuumContourAngularDifference]
  rw [he] at hh
  norm_num [norm_div] at hh
  linarith [(continuumContourQP_norm θ τ).2]

theorem Molecule.continuumRadialPotential_norm_bound (mol : Molecule) (dir : R3)
    (hdir : ‖dir‖=1) (q : ℂ) (hq₀ : 0 < ‖q‖)
    (hq : ∀ a, 4*‖mol.position a‖+1 ≤ ‖q‖) :
    ‖mol.continuumRadialPotential dir q‖ ≤
      (∑ a, mol.charge a)/‖q‖ + (∑ a, 6*mol.charge a*‖mol.position a‖)/‖q‖^2 := by
  let Z : ℝ := ∑ a, mol.charge a
  let C : ℝ := ∑ a, 6*mol.charge a*‖mol.position a‖
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun a _ => (mol.charge_pos a).le
  have he := mol.continuumRadialPotential_remainder dir hdir q hq
  rw [← Complex.ofReal_sum] at he
  change ‖mol.continuumRadialPotential dir q+(Z:ℂ)*q⁻¹‖ ≤ C/‖q‖^2 at he
  have h := norm_sub_le (mol.continuumRadialPotential dir q+(Z:ℂ)*q⁻¹) ((Z:ℂ)*q⁻¹)
  rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hZ,norm_inv] at h
  have heq : Z*‖q‖⁻¹=Z/‖q‖ := (div_eq_mul_inv _ _).symm
  rw [heq] at h
  change _ ≤ Z/‖q‖+C/‖q‖^2
  linarith

/-- Uniform bound for the true potential/energy coefficient difference at all
exterior radii r≥R, using the nuclear constants and angular slope bound. -/
theorem Molecule.continuumContourPotentialDifference_bound (mol : Molecule) (dir : R3)
    (hdir : ‖dir‖=1) (r θ τ R T : ℝ) (E : ℂ)
    (hR : 0 < R) (hr : R ≤ r) (hT : 0 ≤ T) (hτ : |τ| ≤ T)
    (hQ : ∀ a, 4*‖mol.position a‖+1 ≤ R) :
    ‖mol.continuumContourPotentialDifference dir r θ τ E‖ ≤
      (2+T)*((∑ a, mol.charge a)/R +
        (∑ a, 6*mol.charge a*‖mol.position a‖)/R^2 + ‖E‖) := by
  let Z : ℝ := ∑ a, mol.charge a
  let C : ℝ := ∑ a, 6*mol.charge a*‖mol.position a‖
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun a _ => (mol.charge_pos a).le
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => by have := (mol.charge_pos a).le; positivity
  have hr₀ : 0 < r := hR.trans_le hr
  have hq : ‖continuumContourQ r θ‖=r := by
    simp [continuumContourQ,Complex.norm_exp,Complex.mul_re,Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  have hUq := mol.continuumRadialPotential_norm_bound dir hdir (continuumContourQ r θ)
    (by rw [hq]; exact hr₀) (by rw [hq]; exact fun a => (hQ a).trans hr)
  have hUr := mol.continuumRadialPotential_norm_bound dir hdir (r:ℂ)
    (by simpa [Complex.norm_real,Real.norm_of_nonneg hr₀.le] using hr₀)
    (by simpa [Complex.norm_real,Real.norm_of_nonneg hr₀.le] using fun a => (hQ a).trans hr)
  rw [hq] at hUq
  rw [Complex.norm_real,Real.norm_of_nonneg hr₀.le] at hUr
  have hU : Z/r+C/r^2 ≤ Z/R+C/R^2 := by
    exact add_le_add (div_le_div_of_nonneg_left hZ hR hr)
      (div_le_div_of_nonneg_left hC (sq_pos_of_pos hR) (by gcongr))
  have hUq' := hUq.trans hU
  have hUr' := hUr.trans hU
  let M := Z/R+C/R^2+‖E‖
  have hM : 0 ≤ M := by positivity
  have h1 : ‖mol.continuumRadialPotential dir (continuumContourQ r θ)-E‖ ≤ M :=
    (norm_sub_le _ _).trans (add_le_add hUq' le_rfl)
  have h2 : ‖mol.continuumRadialPotential dir (r:ℂ)-E‖ ≤ M :=
    (norm_sub_le _ _).trans (add_le_add hUr' le_rfl)
  have hqp : ‖continuumContourQP θ τ‖≤1+T := (continuumContourQP_norm θ τ).2.trans (by linarith)
  unfold Molecule.continuumContourPotentialDifference
  calc
    _ ≤ ‖continuumContourQP θ τ*(mol.continuumRadialPotential dir (continuumContourQ r θ)-E)‖ +
      ‖mol.continuumRadialPotential dir (r:ℂ)-E‖ := norm_sub_le _ _
    _ ≤ (1+T)*M+M := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hqp h1 (norm_nonneg _) (by linarith)) h2
    _ = _ := by change (1+T)*M+M=(2+T)*M; ring

end MolecularGround
