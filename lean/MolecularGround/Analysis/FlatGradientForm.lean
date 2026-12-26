module

public import MolecularGround.Analysis.FlatHessianGeometry

/-!
# Quadratic forms of a gradient

The form `∑ h i j ⟪g i, g j⟫` for vectors `g i` of a Hilbert space: a bound by the entries of `h`,
and the value for a radial Hessian.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bound for the entries of `h` gives a bound for the form, with the dimension as a factor. -/
lemma flatGradientForm_error (h : ι → ι → ℝ) (g : ι → H) {C : ℝ}
    (hC : 0 ≤ C) (hh : ∀ i j, |h i j| ≤ C) :
    |∑ i, ∑ j, h i j * ⟪g i,g j⟫_ℝ| ≤ C * (Fintype.card ι : ℝ) * ∑ i,‖g i‖^2 := by
  calc |∑ i, ∑ j, h i j * ⟪g i,g j⟫_ℝ| ≤ ∑ i, ∑ j, |h i j * ⟪g i,g j⟫_ℝ| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, C*((‖g i‖^2+‖g j‖^2)/2) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        apply mul_le_mul (hh i j) _ (abs_nonneg _) hC
        exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖g i‖-‖g j‖)])
    _ = _ := by
        calc _ = ∑ i,∑ j,(C/2*‖g i‖^2+C/2*‖g j‖^2) := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _; ring
          _ = _ := by
              simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
              ring

/-- The form of a radial Hessian. -/
lemma flatGradientForm_radial [DecidableEq ι] (n : ι → ℝ) (g : ι → H) (a b : ℝ) :
    (∑ i,∑ j,(a*n i*n j+b*((if i=j then 1 else 0)-n i*n j))*⟪g i,g j⟫_ℝ) =
      a*‖∑ i,n i • g i‖^2 + b*((∑ i,‖g i‖^2)-‖∑ i,n i • g i‖^2) := by
  have hrad : (∑ i,∑ j,n i*n j*⟪g i,g j⟫_ℝ) = ‖∑ i,n i • g i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [real_inner_smul_left,real_inner_smul_right]; ring
  have hdiag : (∑ i,∑ j,(if i=j then (1:ℝ) else 0)*⟪g i,g j⟫_ℝ) = ∑ i,‖g i‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _),real_inner_self_eq_norm_sq]
  calc
    _ = a*(∑ i,∑ j,n i*n j*⟪g i,g j⟫_ℝ) +
      b*((∑ i,∑ j,(if i=j then (1:ℝ) else 0)*⟪g i,g j⟫_ℝ)-(∑ i,∑ j,n i*n j*⟪g i,g j⟫_ℝ)) := by
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hrad,hdiag]
end MolecularGround

