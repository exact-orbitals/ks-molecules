module

public import MolecularGround.Analysis.OneElectronLevelsCore
public import MolecularGround.Analysis.ExteriorWeight

/-!
# The levels of one electron

Below every negative number there are finitely many levels, each of finite dimension, and the
eigenfunctions decay exponentially at every rate below `√(-2b)`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

theorem oneElectronLevels (hLC : LocalCompactness) : OneElectronLevels := by
  intro mol
  obtain ⟨c, hc, h⟩ := exists_isShiftedInverse mol
  obtain ⟨B, hB⟩ := h c le_rfl
  refine ⟨fun b hb => finite_negative_levels hLC mol hc hb hB,
    fun b hb => finite_negative_level_span hLC mol hb hB, ?_⟩
  intro b hb u hu t ht
  obtain ⟨g, hg⟩ := hu.hasH2_of_inverse hB
  by_cases h : t ≤ 0
  · refine memLp_smul_of_bounded (b := fun y : R3 => Real.exp (t*‖y‖)) (by fun_prop) (C := 1) ?_ hu.memLp
    intro y
    rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg y)
  have ht₀ : 0 < t := lt_of_not_ge h
  have ht₂ : t^2 < -2*b := by
    rw [← Real.sq_sqrt (by linarith : 0 ≤ -2*b)]
    exact pow_lt_pow_left₀ ht ht₀.le (by norm_num)
  obtain ⟨C, hC, hw⟩ := exists_weighted_bound mol ht₀.le (L := b) (by linarith)
  have hr : MemLp (fun y => Real.exp (t*‖y‖) • mol.residual b u (fun y => (-2*(mol.potential y+b)) • u y) y) 2 volume := by
    rw [residual_eigen_zero]
    simpa using (MemLp.zero : MemLp (0 : R3 → ℂ) 2 volume)
  exact (hw hg hr u (Or.inl rfl)).1

end MolecularGround
