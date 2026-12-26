module

public import MolecularGround.Analysis.Limits

/-!
# The energy of a function in `H¹`

The attraction of one electron by the nuclei is bounded by a small part of its kinetic energy, a
small constant, and a constant near the nuclei (`exists_integral_potential_le`). So the energy
bounds the gradient (`exists_gradient_le_energyForm`), and it is bounded by the norm in `H¹`
(`exists_energyForm_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {u : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}

/-- The attraction is small far from the nuclei and small compared to `1/|y - Rₐ|²` near them. -/
lemma exists_potential_le (mol : Molecule) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ y : R3, mol.potential y ≤
      ε * ∑ a, ‖y - mol.position a‖⁻¹ ^ 2 + η + if ‖y‖ < R then C else 0 := by
  set K : ℝ := mol.numNuclei + 1
  have hK : 0 < K := by positivity
  set R : ℝ := ∑ a, (‖mol.position a‖ + mol.charge a / (η / K))
  have hZ := fun a => (mol.charge_pos a).le
  refine ⟨∑ a, mol.charge a ^ 2 / (4 * ε), R, by positivity, fun y => ?_⟩
  have h1 : ∀ a, mol.charge a / dist y (mol.position a) ≤
      ε * ‖y - mol.position a‖⁻¹ ^ 2 + η / K +
        if ‖y‖ < R then mol.charge a ^ 2 / (4 * ε) else 0 := by
    intro a
    rw [dist_eq_norm, div_eq_mul_inv]
    have h0 : 0 < η / K := by positivity
    split_ifs with hy
    · set t := ‖y - mol.position a‖⁻¹
      have h3 : ε * t ^ 2 + mol.charge a ^ 2 / (4 * ε) - mol.charge a * t =
          (2 * ε * t - mol.charge a) ^ 2 / (4 * ε) := by
        field_simp
        ring
      have h4 : 0 ≤ (2 * ε * t - mol.charge a) ^ 2 / (4 * ε) := by positivity
      linarith
    · have h2 : ‖mol.position a‖ + mol.charge a / (η / K) ≤ R :=
        Finset.single_le_sum (f := fun a => ‖mol.position a‖ + mol.charge a / (η / K))
          (fun a _ => add_nonneg (norm_nonneg _) (div_nonneg (hZ a) h0.le)) (Finset.mem_univ a)
      have h3 : mol.charge a / (η / K) ≤ ‖y - mol.position a‖ := by
        linarith [norm_sub_norm_le y (mol.position a), not_lt.1 hy]
      have h4 : 0 < ‖y - mol.position a‖ :=
        (div_pos (mol.charge_pos a) h0).trans_le h3
      have h5 : mol.charge a * ‖y - mol.position a‖⁻¹ ≤ η / K := by
        rw [← div_eq_mul_inv, div_le_iff₀ h4]
        rwa [div_le_iff₀' h0] at h3
      have h6 : 0 ≤ ε * ‖y - mol.position a‖⁻¹ ^ 2 := by positivity
      linarith
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ _a : Fin mol.numNuclei, η / K ≤ η := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
      div_le_iff₀ hK]
    nlinarith
  have h3 : (∑ a, if ‖y‖ < R then mol.charge a ^ 2 / (4 * ε) else 0) =
      if ‖y‖ < R then ∑ a, mol.charge a ^ 2 / (4 * ε) else 0 := by
    split_ifs <;> simp
  rw [h3]
  linarith

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {w : Config n → F}
  {dw : Fin n × Fin 3 → Config n → F}

lemma HasH1Gradient.integrable_sq (h : HasH1Gradient w dw) : Integrable fun x => ‖w x‖ ^ 2 :=
  h.memLp.integrable_norm_pow two_ne_zero

lemma HasH1Gradient.integrable_gradient_sq (h : HasH1Gradient w dw) (i : Fin n × Fin 3) :
    Integrable fun x => ‖dw i x‖ ^ 2 :=
  (h.memLp_gradient i).integrable_norm_pow two_ne_zero

lemma HasH1Gradient.integrable_potential [CompleteSpace F] (h : HasH1Gradient w dw)
    (mol : Molecule) (j : Fin n) :
    Integrable fun x => mol.potential (pos x j) * ‖w x‖ ^ 2 := by
  have h1 := integrable_finsetSum Finset.univ fun a _ => (integrable_inner_of_memLp
    (h.hardy_nucleus j (mol.position a)).1 h.memLp).const_mul (mol.charge a)
  refine h1.congr (ae_of_all _ fun x => ?_)
  simp only [Molecule.potential, Finset.sum_mul, real_inner_smul_left, real_inner_self_eq_norm_sq,
    dist_eq_norm, div_eq_mul_inv, mul_assoc]

end

/-- **The attraction of one electron.** -/
lemma exists_integral_potential_le (mol : Molecule) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (j : Fin n) (u : Config n → ℂ)
      (g : Fin n × Fin 3 → Config n → ℂ), HasH1Gradient u g →
      ∫ x, mol.potential (pos x j) * ‖u x‖ ^ 2 ≤ ε * (∑ a, ∫ x, ‖g (j, a) x‖ ^ 2) +
        η * (∫ x, ‖u x‖ ^ 2) + C * ∫ x, if ‖pos x j‖ < R then ‖u x‖ ^ 2 else 0 := by
  set K : ℝ := 4 * (mol.numNuclei + 1)
  have hK : 0 < K := by positivity
  obtain ⟨C, R, hC, hV⟩ := exists_potential_le mol (div_pos hε hK) hη
  refine ⟨C, R, hC, fun {n} j u g h => ?_⟩
  have h1 : ∀ a, MemLp (fun x => ‖pos x j - mol.position a‖⁻¹ • u x) 2 volume ∧
      ∫ x, ‖‖pos x j - mol.position a‖⁻¹ • u x‖ ^ 2 ≤ 4 * ∑ a, ∫ x, ‖g (j, a) x‖ ^ 2 :=
    fun a => h.hardy (isRelative_posL j) (mol.position a)
  have i1 : Integrable fun x => ε / K * ∑ a, ‖‖pos x j - mol.position a‖⁻¹ • u x‖ ^ 2 :=
    (integrable_finsetSum _ fun a _ => (h1 a).1.integrable_norm_pow two_ne_zero).const_mul _
  have i2 := h.integrable_sq.const_mul η
  have i3 : Integrable fun x => if ‖pos x j‖ < R then ‖u x‖ ^ 2 else 0 := by
    have h2 : MeasurableSet {x : Config n | ‖pos x j‖ < R} :=
      (isOpen_lt (posL j).continuous.norm continuous_const).measurableSet
    exact (h.integrable_sq.indicator h2).congr (ae_of_all _ fun x => by
      simp [Set.indicator_apply])
  have h2 : ∫ x, mol.potential (pos x j) * ‖u x‖ ^ 2 ≤
      ∫ x, (ε / K * ∑ a, ‖‖pos x j - mol.position a‖⁻¹ • u x‖ ^ 2 + η * ‖u x‖ ^ 2 +
        C * if ‖pos x j‖ < R then ‖u x‖ ^ 2 else 0) := by
    refine integral_mono (h.integrable_potential mol j) ((i1.add i2).add (i3.const_mul C))
      fun x => ?_
    refine (mul_le_mul_of_nonneg_right (hV (pos x j)) (sq_nonneg _)).trans (le_of_eq ?_)
    simp only [norm_smul, mul_pow, norm_inv, norm_norm, ← Finset.sum_mul]
    split_ifs <;> ring
  refine h2.trans ((integral_add (i1.add i2) (i3.const_mul C)).trans_le ?_)
  rw [integral_const_mul]
  refine add_le_add_left ((integral_add i1 i2).trans_le ?_) _
  rw [integral_const_mul, integral_const_mul]
  refine add_le_add_left ?_ _
  rw [integral_finsetSum _ fun a _ => (h1 a).1.integrable_norm_pow two_ne_zero]
  have hS : 0 ≤ ∑ a, ∫ x, ‖g (j, a) x‖ ^ 2 := by positivity
  have h3 := Finset.sum_le_card_nsmul Finset.univ
    (fun a => ∫ x, ‖‖pos x j - mol.position a‖⁻¹ • u x‖ ^ 2) _ fun a _ => (h1 a).2
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  have h4 : (mol.numNuclei : ℝ) * 4 ≤ K := by simp only [K]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg hε.le hS)]

/-- The energy `∫ (½ |∇u|² + V |u|²)` of a function in `H¹`. -/
def energyForm (mol : Molecule) (u : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ) : ℝ :=
  ∫ x, (1 / 2 * ∑ q, ‖g q x‖ ^ 2 + mol.coulombEnergy x * ‖u x‖ ^ 2)

lemma HasH1Gradient.integrable_coulomb (h : HasH1Gradient u g) (mol : Molecule) :
    Integrable fun x => mol.coulombEnergy x * ‖u x‖ ^ 2 :=
  (integrable_inner_of_memLp (h.memLp_coulombEnergy_smul (mol := mol)) h.memLp).congr
    (ae_of_all _ fun x => by simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])

lemma HasH1Gradient.integrable_kinetic (h : HasH1Gradient u g) :
    Integrable fun x => 1 / 2 * ∑ q, ‖g q x‖ ^ 2 :=
  (integrable_finsetSum _ fun q _ => h.integrable_gradient_sq q).const_mul _

lemma HasH1Gradient.energyForm_eq (h : HasH1Gradient u g) (mol : Molecule) :
    energyForm mol u g = 1 / 2 * (∑ q, ∫ x, ‖g q x‖ ^ 2) +
      ∫ x, mol.coulombEnergy x * ‖u x‖ ^ 2 := by
  refine (integral_add h.integrable_kinetic (h.integrable_coulomb mol)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun q _ => h.integrable_gradient_sq q]

/-- **The energy bounds the gradient.** -/
lemma exists_gradient_le_energyForm (mol : Molecule) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH1Gradient u g →
      1 / 4 * ∑ q, ∫ x, ‖g q x‖ ^ 2 ≤ energyForm mol u g + C * ∫ x, ‖u x‖ ^ 2 := by
  obtain ⟨C, R, hC, hV⟩ := exists_integral_potential_le mol (ε := 1 / 4) (η := 1) (by norm_num)
    one_pos
  refine ⟨n * (1 + C), by positivity, fun u g h => ?_⟩
  have h1 : ∀ j : Fin n, ∫ x, mol.potential (pos x j) * ‖u x‖ ^ 2 ≤
      1 / 4 * (∑ a, ∫ x, ‖g (j, a) x‖ ^ 2) + (1 + C) * ∫ x, ‖u x‖ ^ 2 := fun j => by
    refine (hV j u g h).trans ?_
    have h2 : ∫ x, (if ‖pos x j‖ < R then ‖u x‖ ^ 2 else 0) ≤ ∫ x, ‖u x‖ ^ 2 :=
      integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) h.integrable_sq
        (ae_of_all _ fun x => by
          change (if ‖pos x j‖ < R then ‖u x‖ ^ 2 else 0) ≤ ‖u x‖ ^ 2
          split_ifs
          exacts [le_rfl, sq_nonneg _])
    linarith [mul_le_mul_of_nonneg_left h2 hC]
  have h2 : -∑ j, ∫ x, mol.potential (pos x j) * ‖u x‖ ^ 2 ≤
      ∫ x, mol.coulombEnergy x * ‖u x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun j _ => h.integrable_potential mol j, ← integral_neg]
    refine integral_mono (integrable_finsetSum _ fun j _ => h.integrable_potential mol j).neg
      (h.integrable_coulomb mol) fun x => ?_
    change -∑ j, mol.potential (pos x j) * ‖u x‖ ^ 2 ≤ _
    rw [← Finset.sum_mul, ← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h3 : 0 ≤ ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    rw [Molecule.coulombEnergy]
    linarith
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Fintype.sum_prod_type (f := fun p :
    Fin n × Fin 3 => ∫ x, ‖g p x‖ ^ 2), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc] at h3
  rw [h.energyForm_eq]
  linarith

/-- **The energy is bounded by the norm in `H¹`.** -/
lemma exists_energyForm_le (mol : Molecule) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH1Gradient u g →
      energyForm mol u g ≤ C * (∑ q, ∫ x, ‖g q x‖ ^ 2) + ∫ x, ‖u x‖ ^ 2 := by
  obtain ⟨C, hC, hV⟩ := exists_coulomb_bound mol n
  refine ⟨1 / 2 + C, by positivity, fun u g h => ?_⟩
  have i1 := (h.memLp_coulombEnergy_smul (mol := mol)).integrable_norm_pow two_ne_zero
  have h1 : ∫ x, mol.coulombEnergy x * ‖u x‖ ^ 2 ≤
      (∫ x, ‖mol.coulombEnergy x • u x‖ ^ 2) + ∫ x, ‖u x‖ ^ 2 := by
    refine (integral_mono (h.integrable_coulomb mol) (i1.add h.integrable_sq) fun x => ?_).trans
      (integral_add i1 h.integrable_sq).le
    change _ ≤ ‖mol.coulombEnergy x • u x‖ ^ 2 + ‖u x‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (sq_nonneg (mol.coulombEnergy x - 1)) (sq_nonneg ‖u x‖),
      mul_nonneg (sq_nonneg (mol.coulombEnergy x)) (sq_nonneg ‖u x‖), sq_nonneg ‖u x‖]
  rw [h.energyForm_eq]
  linarith [hV u g h]

end MolecularGround
