module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Analysis.ExteriorEstimate

/-! Graph norm bound uniform over the three unit-charge nuclear placements. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

/-- Hardy control with a single numerical constant for all equilateral trimers. -/
theorem EquilateralTrimer.uniform_coulomb_sq {D : ℝ} (g : EquilateralTrimer D)
    {w : Config 3 → ℂ} {du : Fin 3 × Fin 3 → Config 3 → ℂ} (h : HasH1Gradient w du) :
    (∫ x, ‖g.molecule.coulombEnergy x • w x‖ ^ 2) ≤ 1296 * ∑ i, ∫ x, ‖du i x‖ ^ 2 := by
  let mol := g.molecule
  change (∫ x, ‖mol.coulombEnergy x • w x‖ ^ 2) ≤ _
  let κ := (Fin 3 × Fin mol.numNuclei) ⊕ (Fin 3 × Fin 3)
  let c : κ → ℝ := Sum.elim (fun p => mol.charge p.2 ^ 2 * 4) fun _ => 4
  have hC : (Fintype.card κ : ℝ) * ∑ k, c k = 1296 := by
    simp only [κ, c, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_prod_type]
    have hc (a : Fin mol.numNuclei) : mol.charge a = 1 := rfl
    have hn : mol.numNuclei = 3 := rfl
    simp only [hc]
    simp [hn, Fintype.card_fin]
    norm_num
  rw [← hC]
  let T : κ → Config 3 → ℂ := Sum.elim
    (fun p x => (-mol.charge p.2) • ‖pos x p.1 - mol.position p.2‖⁻¹ • w x)
    fun p x => (if p.1 < p.2 then ‖pos x p.1 - pos x p.2‖⁻¹ else 0) • w x
  have hS : 0 ≤ ∑ i, ∫ x, ‖du i x‖ ^ 2 := by positivity
  have h1 : ∀ k, MemLp (T k) 2 volume ∧ ∫ x, ‖T k x‖ ^ 2 ≤ c k * ∑ i, ∫ x, ‖du i x‖ ^ 2 := by
    rintro (⟨j, a⟩ | ⟨j, k⟩)
    · obtain ⟨h2, h3⟩ := h.hardy_nucleus j (mol.position a)
      refine ⟨h2.const_smul (-mol.charge a), ?_⟩
      simp only [T, Sum.elim_inl, c, norm_smul (-mol.charge a), mul_pow, norm_neg,
        Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    · by_cases hjk : j < k
      · obtain ⟨h2, h3⟩ := h.hardy (isRelative_sub hjk.ne) 0
        simp only [sub_zero, sub_apply, posL_apply] at h2 h3
        refine ⟨by simpa only [T, Sum.elim_inr, hjk, ite_true] using h2, ?_⟩
        simp only [T, Sum.elim_inr, c, hjk, ite_true]
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun j => ∑ a, ∫ x, ‖du (j, a) x‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ j)
      · refine ⟨by simp [T, hjk], ?_⟩
        simp only [T, Sum.elim_inr, c, hjk, ite_false, zero_smul, norm_zero]
        simpa using hS
  have h2 : ∀ x, mol.coulombEnergy x • w x = ∑ k, T k x := by
    intro x
    simp only [T, κ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      Molecule.coulombEnergy, Molecule.potential, dist_eq_norm, add_smul, neg_smul,
      Finset.sum_smul, smul_smul, div_eq_mul_inv, one_mul,
      neg_mul, Finset.sum_neg_distrib]
  simp only [h2]
  refine (integral_sq_norm_sum_le fun k => (h1 k).1).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (h1 k).2) (Nat.cast_nonneg _)

private lemma laplacian_algebra (W E : ℝ) (w l s : ℂ)
    (hs : s = -(1 / 2 : ℝ) • l + (W - E) • w) :
    ‖l‖ ^ 2 ≤ 12 * ‖W • w‖ ^ 2 + 12 * E ^ 2 * ‖w‖ ^ 2 + 12 * ‖s‖ ^ 2 := by
  have h1 : l = (2 : ℝ) • W • w - (2 : ℝ) • E • w - (2 : ℝ) • s := by
    rw [hs]
    module
  have h2 : ‖l‖ ≤ 2 * ‖W • w‖ + 2 * (|E| * ‖w‖) + 2 * ‖s‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_smul (2 : ℝ), norm_smul (2 : ℝ), norm_smul E, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_two]
    · rw [norm_smul (2 : ℝ), Real.norm_eq_abs, abs_two]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : (|E| * ‖w‖) ^ 2 = E ^ 2 * ‖w‖ ^ 2 := by rw [mul_pow, sq_abs]
  generalize ‖W • w‖ = a at *
  generalize |E| * ‖w‖ = b at *
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - ‖s‖), sq_nonneg (b - ‖s‖)]

/-- Uniform graph estimate for the actual three-electron Coulomb operator at
bounded scalar shifts. -/
theorem EquilateralTrimer.uniform_laplacian_graph {D : ℝ} (g : EquilateralTrimer D)
    {E : ℝ} (hE : |E| ≤ 2) {w l : Config 3 → ℂ}
    {du : Fin 3 × Fin 3 → Config 3 → ℂ} (h : HasH2Laplacian w du l) :
    (eLpNorm l 2 volume).toReal ≤ 20000 *
      ((eLpNorm w 2 volume).toReal + (eLpNorm (g.molecule.shifted E w l) 2 volume).toReal) := by
  let A := (eLpNorm w 2 volume).toReal
  let B := (eLpNorm l 2 volume).toReal
  let S := (eLpNorm (g.molecule.shifted E w l) 2 volume).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hInner := h.integral_inner_gradient h.hasH1Gradient
  have hG : (∑ i, ∫ z, ‖du i z‖ ^ 2) ≤ A * B := by
    have hn := neg_le_abs (∫ z, ⟪l z,w z⟫_ℝ)
    have hPair := abs_real_inner_le_norm (h.memLp_laplacian.toLp l) (h.hasH1Gradient.memLp.toLp w)
    rw [inner_eq_integral_of_ae h.memLp_laplacian.coeFn_toLp h.hasH1Gradient.memLp.coeFn_toLp,
      Lp.norm_toLp, Lp.norm_toLp, mul_comm] at hPair
    simp only [real_inner_self_eq_norm_sq] at hInner
    rw [hInner]
    exact hn.trans hPair
  have hHardy := (uniform_coulomb_sq g h.hasH1Gradient).trans
    (mul_le_mul_of_nonneg_left hG (by norm_num))
  have hv := (h.hasH1Gradient.memLp_coulombEnergy_smul (mol := g.molecule)).integrable_norm_pow
    two_ne_zero
  have hw := h.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have hr := (h.memLp_shifted (mol := g.molecule) (E := E)).integrable_norm_pow two_ne_zero
  have hl : (∫ z, ‖l z‖ ^ 2) ≤
      12 * (∫ z, ‖g.molecule.coulombEnergy z • w z‖ ^ 2) +
      12 * E ^ 2 * (∫ z, ‖w z‖ ^ 2) + 12 * ∫ z, ‖g.molecule.shifted E w l z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hv.const_mul _) (hw.const_mul _)]
    erw [← integral_add ((hv.const_mul _).add (hw.const_mul _)) (hr.const_mul _)]
    exact integral_mono (h.memLp_laplacian.integrable_norm_pow two_ne_zero)
      (((hv.const_mul _).add (hw.const_mul _)).add (hr.const_mul _))
      fun z => laplacian_algebra _ _ _ _ _ rfl
  rw [← toReal_eLpNorm_sq h.memLp_laplacian, ← toReal_eLpNorm_sq h.hasH1Gradient.memLp,
    ← toReal_eLpNorm_sq h.memLp_shifted] at hl
  have hEsq : E ^ 2 ≤ 4 := by nlinarith [(abs_le.mp hE).1, (abs_le.mp hE).2]
  have hBSq : B ^ 2 ≤ 15552 * A * B + 48 * A ^ 2 + 12 * S ^ 2 := by
    change B ^ 2 ≤ 12 * (∫ z, ‖g.molecule.coulombEnergy z • w z‖ ^ 2) +
        12 * E ^ 2 * A ^ 2 + 12 * S ^ 2 at hl
    nlinarith only [hl,hHardy,mul_le_mul_of_nonneg_right hEsq (sq_nonneg A)]
  change B ≤ 20000 * (A + S)
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  nlinarith only [hBSq,sq_nonneg (B - 15552 * A),sq_nonneg A,sq_nonneg S,mul_nonneg hA hS]

end MolecularGround.Fractional.Trimer
