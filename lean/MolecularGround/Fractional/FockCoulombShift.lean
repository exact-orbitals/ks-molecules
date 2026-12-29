module

public import MolecularGround.Fractional.Fock
public import MolecularGround.Analysis.Attraction

/-!
# A uniform shift per electron

The tagged-electron attraction estimate is uniform in the sector size.
Summing it costs one copy of the shift per electron and uses each Cartesian
derivative once. Electron-electron repulsion is nonnegative.
-/

open MeasureTheory

public section

namespace MolecularGround.Fractional

/-- The sector-independent per-electron shift also leaves a quarter of the
gradient norm squared in the lower form bound. -/
theorem exists_uniform_coulomb_form_shift (mol : Molecule) :
    ∃ shift : ℝ, 0 ≤ shift ∧ ∀ {n : ℕ} (u : Config n → ℂ)
      (g : Fin n × Fin 3 → Config n → ℂ), HasH1Gradient u g →
      1 / 4 * (∑ q, ∫ x, ‖g q x‖ ^ 2) ≤
        energyForm mol u g + shift * (n : ℝ) * ∫ x, ‖u x‖ ^ 2 := by
  obtain ⟨C, R, hC, hV⟩ := exists_integral_potential_le mol (ε := 1 / 4) (η := 1)
    (by norm_num) one_pos
  refine ⟨1 + C, by positivity, fun {n} u g h => ?_⟩
  have hAttraction (j : Fin n) :
      (∫ x, mol.potential (pos x j) * ‖u x‖ ^ 2) ≤
        1 / 4 * (∑ a, ∫ x, ‖g (j, a) x‖ ^ 2) + (1 + C) * ∫ x, ‖u x‖ ^ 2 := by
    refine (hV j u g h).trans ?_
    have hMass : (∫ x, if ‖pos x j‖ < R then ‖u x‖ ^ 2 else 0) ≤ ∫ x, ‖u x‖ ^ 2 :=
      integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) h.integrable_sq
        (ae_of_all _ fun x => by
          change (if ‖pos x j‖ < R then ‖u x‖ ^ 2 else 0) ≤ ‖u x‖ ^ 2
          split_ifs
          exacts [le_rfl, sq_nonneg _])
    linarith [mul_le_mul_of_nonneg_left hMass hC]
  have hDropRepulsion : -(∑ j, ∫ x, mol.potential (pos x j) * ‖u x‖ ^ 2) ≤
      ∫ x, mol.coulombEnergy x * ‖u x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun j _ => h.integrable_potential mol j, ← integral_neg]
    refine integral_mono (integrable_finsetSum _ fun j _ => h.integrable_potential mol j).neg
      (h.integrable_coulomb mol) fun x => ?_
    change -(∑ j, mol.potential (pos x j) * ‖u x‖ ^ 2) ≤ _
    rw [← Finset.sum_mul, ← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hRepulsion : 0 ≤ ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    rw [Molecule.coulombEnergy]
    linarith
  have hTotal := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hAttraction j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Fintype.sum_prod_type (f := fun p :
    Fin n × Fin 3 => ∫ x, ‖g p x‖ ^ 2), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hTotal
  rw [h.energyForm_eq]
  linarith

/-- One real shift per electron makes every interacting Coulomb sector form
nonnegative. The shift is independent of the number sector and its state. -/
theorem exists_isCoulombShift (mol : Molecule) : ∃ shift : ℝ, IsCoulombShift mol shift := by
  obtain ⟨shift, hshift, h⟩ := exists_uniform_coulomb_form_shift mol
  refine ⟨shift, hshift, fun n s => ?_⟩
  have hs (σ : Spins n) :
      0 ≤ energyForm mol (s.ψ σ) (s.grad σ) + shift * (n : ℝ) * ∫ x, ‖s.ψ σ x‖ ^ 2 :=
    (by positivity : 0 ≤ 1 / 4 * (∑ q, ∫ x, ‖s.grad σ q x‖ ^ 2)).trans
      (h _ _ (s.hasH1Gradient σ))
  have hsum := Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ) => hs σ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  exact hsum

end MolecularGround.Fractional
