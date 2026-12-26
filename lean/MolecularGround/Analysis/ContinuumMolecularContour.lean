module

public import MolecularGround.MainDefinitions
public import MolecularGround.Analysis.ContinuumRadialCoulomb

/-! # The potential of the nuclei on the exterior of a contour

The direction is a unit vector in `ℝ³`. The exterior branch of the Coulomb potential, with the
charges and positions of the nuclei, agrees on the real axis with the potential of one electron.
The contour forms use this potential.
-/

open Complex MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- The complex exterior potential `U(qω)`, with the negative electron attraction sign. -/
def Molecule.continuumRadialPotential (mol : Molecule) (ω : R3) (q : ℂ) : ℂ :=
  ∑ a, -(mol.charge a : ℂ) * continuumRadialInverseDistance
    (inner ℝ ω (mol.position a)) (‖mol.position a‖^2) q

private theorem continuum_direction_inner_bound (ω R : R3) (hω : ‖ω‖ = 1) :
    |inner ℝ ω R| ≤ ‖R‖ := by
  simpa [Real.norm_eq_abs, hω] using (norm_inner_le_norm (𝕜 := ℝ) ω R)

theorem Molecule.continuumRadialPotential_remainder (mol : Molecule) (ω : R3) (hω : ‖ω‖ = 1)
    (q : ℂ) (hq : ∀ a, 4*‖mol.position a‖+1 ≤ ‖q‖) :
    ‖mol.continuumRadialPotential ω q + (∑ a, (mol.charge a : ℂ)) * q⁻¹‖ ≤
      (∑ a, 6*mol.charge a*‖mol.position a‖) / ‖q‖^2 := by
  exact MolecularGround.continuumRadialPotential_remainder
    (fun a => ‖mol.position a‖) (fun a => inner ℝ ω (mol.position a))
    (fun a => ‖mol.position a‖^2) mol.charge (fun _ => norm_nonneg _)
    (fun _ => continuum_direction_inner_bound ω _ hω) (fun _ => sq_nonneg _)
    (fun _ => le_rfl) (fun a => (mol.charge_pos a).le) q hq

/-- The complex radial continuation is holomorphic on every exterior ray. -/
theorem Molecule.continuumRadialPotential_differentiableAt (mol : Molecule)
    (ω : R3) (hω : ‖ω‖ = 1) (q : ℂ) (hq : ∀ a, 4*‖mol.position a‖+1 ≤ ‖q‖) :
    DifferentiableAt ℂ (mol.continuumRadialPotential ω) q := by
  unfold Molecule.continuumRadialPotential
  apply DifferentiableAt.fun_sum
  intro i _
  exact (continuumRadialInverseDistance_differentiableAt (norm_nonneg _)
      (continuum_direction_inner_bound ω (mol.position i) hω) (sq_nonneg _) le_rfl (hq i)).const_mul _

private theorem continuum_real_radial_distance (ω R : R3) (hω : ‖ω‖ = 1)
    (q : ℝ) (hq : 0 ≤ q) :
    Real.sqrt (q^2 - 2 * inner ℝ ω R * q + ‖R‖^2) = dist (q • ω) R := by
  have hs : ‖q • ω - R‖^2 = q^2 - 2 * inner ℝ ω R * q + ‖R‖^2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hq, hω, mul_one, inner_smul_left]
    simp
    ring
  rw [← hs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), dist_eq_norm]

/-- The radial continuation has the correct real-axis potential and sign. -/
theorem Molecule.continuumRadialPotential_real (mol : Molecule) (ω : R3) (hω : ‖ω‖ = 1)
    (q : ℝ) (hq : ∀ a, 4*‖mol.position a‖+1 ≤ q) :
    mol.continuumRadialPotential ω (q : ℂ) = -(mol.potential (q • ω) : ℂ) := by
  unfold Molecule.continuumRadialPotential Molecule.potential
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hq0 : 0 ≤ q := by linarith [hq i, norm_nonneg (mol.position i)]
  rw [continuumRadialInverseDistance_real (norm_nonneg _)
    (continuum_direction_inner_bound ω (mol.position i) hω) (sq_nonneg _) le_rfl (hq i),
    continuum_real_radial_distance ω (mol.position i) hω q hq0]
  push_cast
  ring

end MolecularGround
