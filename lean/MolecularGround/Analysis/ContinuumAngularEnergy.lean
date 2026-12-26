module

public import MolecularGround.Analysis.ContinuumPolarDerivative

/-! Exact tangent/radial kinetic-energy split in ambient real coordinates.
It applies to complex-valued fields by their real Hilbert structure.
The angular part uses precisely the rotation fields of D5's Casimir
calculus, avoiding a duplicate spherical differential structure. -/

open scoped InnerProductSpace BigOperators

@[expose] public noncomputable section

namespace MolecularGround

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sum of squared infinitesimal-rotation derivatives plus radial-gradient
square equals total gradient square for a unit direction. -/
theorem continuum_angular_energy_split (ω : ι → ℝ) (g : ι → H)
    (hω : ∑ i, ω i^2 = 1) :
    (∑ i, ‖g i‖^2) =
      ‖∑ i, ω i • g i‖^2 + (1/2:ℝ)*(∑ i, ∑ j, ‖ω i • g j-ω j • g i‖^2) := by
  let R := ∑ i, ω i • g i
  have hr : ‖R‖^2 = ∑ i, ∑ j, ω i * ω j * inner ℝ (g i) (g j) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold R
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_comm (g j) (g i)]
    ring
  have hpoint (i j : ι) : ‖ω i • g j-ω j • g i‖^2 =
      ω i^2*‖g j‖^2 + ω j^2*‖g i‖^2 - 2*(ω i*ω j*inner ℝ (g j) (g i)) := by
    rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    ring
  have hA : (∑ i,∑ j,ω i^2*‖g j‖^2) = ∑ i, ‖g i‖^2 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,hω,one_mul]
  have hB : (∑ i,∑ j,ω j^2*‖g i‖^2) = ∑ i, ‖g i‖^2 := by
    rw [Finset.sum_comm]
    exact hA
  have hC : (∑ i,∑ j,2*(ω i*ω j*inner ℝ (g j) (g i)))=2*‖R‖^2 := by
    simp_rw [← Finset.mul_sum]
    rw [hr]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_comm]
  change _ = ‖R‖^2 + (1/2:ℝ)*(∑ i,∑ j,‖ω i • g j-ω j • g i‖^2)
  simp_rw [hpoint,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hA,hB,hC]
  ring

end MolecularGround
