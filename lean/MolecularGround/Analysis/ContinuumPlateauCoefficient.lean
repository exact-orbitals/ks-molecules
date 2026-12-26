module

public import MolecularGround.Analysis.ContinuumComplexCartesian

/-! The analytic coefficient of the equation `Δu = 2 exp(2iα) (U(e^{iα} y) - E) u` on a rotated ray. -/

@[expose] public noncomputable section
namespace MolecularGround

def Molecule.continuumPlateauCoefficient (mol : Molecule) (y₀ : R3) (α : ℝ) (E : ℂ)
    (z : ContinuumComplexR3) : ℂ :=
  2*Complex.exp ((2*α:ℂ)*Complex.I)*(mol.continuumCartesianPotential y₀ α z-E)

theorem Molecule.continuumPlateauCoefficient_analytic (mol : Molecule) (y₀ : R3) (α : ℝ) (E : ℂ)
    (z : ContinuumComplexR3) (hR : ∀ a,4*‖mol.position a‖+1 ≤ ‖y₀‖)
    (hz : ‖z-continuumRealEmbed y₀‖ ≤ ‖y₀‖/16) :
    AnalyticAt ℂ (mol.continuumPlateauCoefficient y₀ α E) z := by
  have h := mol.continuumCartesianPotential_analytic y₀ α z hR hz
  unfold Molecule.continuumPlateauCoefficient
  exact analyticAt_const.fun_mul (h.fun_sub analyticAt_const)

theorem Molecule.continuumPlateauCoefficient_bound (mol : Molecule) (y₀ : R3) (α : ℝ) (E : ℂ)
    (z : ContinuumComplexR3) (hR : ∀ a,4*‖mol.position a‖+1 ≤ ‖y₀‖)
    (hz : ‖z-continuumRealEmbed y₀‖ ≤ ‖y₀‖/16) :
    ‖mol.continuumPlateauCoefficient y₀ α E z‖ ≤
      2*(3*(∑ a, mol.charge a)/‖y₀‖ + ‖E‖) := by
  have h := mol.continuumCartesianPotential_bound y₀ α z hR hz
  unfold Molecule.continuumPlateauCoefficient
  rw [norm_mul,norm_mul]
  have hrot : ‖Complex.exp ((2*α:ℂ)*Complex.I)‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
  rw [hrot,mul_one]
  norm_num
  have hh := norm_sub_le (mol.continuumCartesianPotential y₀ α z) E
  linarith

theorem Molecule.continuumPlateauCoefficient_real (mol : Molecule) (y₀ x : R3)
    (α : ℝ) (E : ℂ) (hy : 0<‖y₀‖) (hx : ∀ a,4*‖mol.position a‖+1≤‖x‖) :
    mol.continuumPlateauCoefficient y₀ α E (continuumRealEmbed x) =
      2*Complex.exp ((2*α:ℂ)*Complex.I)*
      (mol.continuumRadialPotential (‖x‖⁻¹ • x)
        ((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))-E) := by
  unfold Molecule.continuumPlateauCoefficient
  rw [mol.continuumCartesianPotential_real y₀ x α hy hx]

end MolecularGround
