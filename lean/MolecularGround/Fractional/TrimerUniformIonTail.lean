module

public import MolecularGround.Fractional.TrimerLowSectorUpper
public import MolecularGround.Analysis.Tails
public import MolecularGround.Proofs.Binding

/-! The quantitative exterior radius in the ionic Coulomb localization estimate. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Explicit radius in the pinned attraction estimate. -/
def ionThresholdRadius (mol : Molecule) (η : ℝ) : ℝ :=
  ∑ a, (‖mol.position a‖ + mol.charge a / (η / (mol.numNuclei + 1)))

private lemma potential_le_on_radius (mol : Molecule) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ y : R3, mol.potential y ≤ ε * ∑ a, ‖y - mol.position a‖⁻¹ ^ 2 + η +
      if ‖y‖ < ionThresholdRadius mol η then (∑ a, mol.charge a ^ 2 / (4 * ε)) else 0 := by
  set K : ℝ := mol.numNuclei + 1
  have hK : 0 < K := by positivity
  set R : ℝ := ionThresholdRadius mol η
  have hR : R = ∑ a, (‖mol.position a‖ + mol.charge a / (η / K)) := rfl
  have hZ := fun a => (mol.charge_pos a).le
  intro y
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
    · have h2 : ‖mol.position a‖ + mol.charge a / (η / K) ≤ R := by
        rw [hR]
        exact Finset.single_le_sum (f := fun a => ‖mol.position a‖ + mol.charge a / (η / K))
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


private lemma integral_potential_le_on_radius (mol : Molecule) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let C := ∑ a, mol.charge a ^ 2 / (4 * (ε / (4 * (mol.numNuclei + 1))))
    let R := ionThresholdRadius mol η
    ∀ {n : ℕ} (j : Fin n) (u : Config n → ℂ)
      (g : Fin n × Fin 3 → Config n → ℂ), HasH1Gradient u g →
      ∫ x, mol.potential (pos x j) * ‖u x‖ ^ 2 ≤ ε * (∑ a, ∫ x, ‖g (j, a) x‖ ^ 2) +
        η * (∫ x, ‖u x‖ ^ 2) + C * ∫ x, if ‖pos x j‖ < R then ‖u x‖ ^ 2 else 0 := by
  set K : ℝ := 4 * (mol.numNuclei + 1)
  have hK : 0 < K := by positivity
  intro C R n j u g h
  have hV := potential_le_on_radius mol (div_pos hε hK) hη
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


/-- The one-electron threshold bound on the explicit radius determined
by nuclear positions, charges and the permitted loss. -/
theorem threshold_bound_on_radius (mol : Molecule) {n : ℕ} {E η : ℝ} (hη : 0 < η)
    (hE : (E : EReal) ≤ groundEnergy mol n) :
    let C := ∑ a, mol.charge a ^ 2 / (4 * ((1/2 : ℝ) / (4 * (mol.numNuclei + 1))))
    let R := ionThresholdRadius mol η
    ∀ (s : State mol (n + 1)) (j : Fin (n + 1)) (b : Config 1 → ℝ), ContDiff ℝ ∞ b →
      ∀ a : Config (n + 1) → ℝ, IsBoundedSmooth a → (∀ x, a x = b ((oneLeaves j).leaving x)) →
      (E - η) * ∑ σ, ∫ x, ‖a x • s.ψ σ x‖ ^ 2 ≤
        ∑ σ, energyForm mol (fun x => a x • s.ψ σ x) (mulGradient a (s.ψ σ) (s.grad σ)) +
          C * ∑ σ, ∫ x, if ‖pos x j‖ < R then ‖a x • s.ψ σ x‖ ^ 2 else 0 := by
  intro C R s j b hb a ha hab
  have hV := integral_potential_le_on_radius mol (ε := 1 / 2) (by norm_num) hη (n := n + 1)
  set e := oneLeaves j
  have he : ∀ i : Fin 1, e (.inl i) = j := oneLeaves_inl j
  have hs := fun σ => (s.hasH1Gradient σ).mul ha
  obtain ⟨A, hA⟩ := ha.bounded
  have hA' : ∀ X, b X ^ 2 ≤ A ^ 2 := fun X => by
    have h1 := hab (e.join X 0)
    rw [e.leaving_join] at h1
    rw [← h1, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA _) 2
  have h1 : 0 ≤ ∑ σ, ∫ x, a x ^ 2 * s.stayingDensity e E σ x := by
    simp only [hab]
    exact s.staying_nonneg e hE (hb.continuous.pow 2) (fun X => sq_nonneg _) hA'
  -- one spin configuration
  have h2 : ∀ σ, (∫ x, a x ^ 2 * s.stayingDensity e E σ x) + E * (∫ x, ‖a x • s.ψ σ x‖ ^ 2) +
      1 / 2 * (∑ i, ∫ x, ‖mulGradient a (s.ψ σ) (s.grad σ) (j, i) x‖ ^ 2) -
        (∫ x, mol.potential (pos x j) * ‖a x • s.ψ σ x‖ ^ 2) ≤
      energyForm mol (fun x => a x • s.ψ σ x) (mulGradient a (s.ψ σ) (s.grad σ)) := by
    intro σ
    have i1 : Integrable fun x => a x ^ 2 * s.stayingDensity e E σ x :=
      (s.integrable_stayingDensity e E σ).bdd_mul (c := A ^ 2)
        (ha.smooth.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _), hab]
          exact hA' _)
    have i2 := (hs σ).integrable_sq.const_mul E
    have i3 := (integrable_finsetSum Finset.univ fun i _ =>
      (hs σ).integrable_gradient_sq (j, i)).const_mul (1 / 2)
    have i4 := (hs σ).integrable_potential mol j
    rw [← integral_const_mul, ← integral_finsetSum _ fun i _ =>
      (hs σ).integrable_gradient_sq (j, i), ← integral_const_mul]
    refine le_trans (le_of_eq ?_) (integral_mono (((i1.add i2).add i3).sub i4)
      ((hs σ).integrable_kinetic.add ((hs σ).integrable_coulomb mol)) fun x => ?_)
    · refine ((integral_sub ((i1.add i2).add i3) i4).trans ?_).symm
      refine congrArg (· - _) ((integral_add (i1.add i2) i3).trans ?_)
      exact congrArg (· + _) (integral_add i1 i2)
    · have h3 := le_coulombEnergy mol e x
      simp only [he, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at h3
      have h4 : ∀ p : Fin n × Fin 3, ‖mulGradient a (s.ψ σ) (s.grad σ) (e (.inr p.1), p.2) x‖ ^ 2 =
          a x ^ 2 * ‖s.grad σ (e (.inr p.1), p.2) x‖ ^ 2 := fun p => by
        have h5 : partialDeriv (e (.inr p.1), p.2) a x = 0 := by
          rw [show a = fun x => b (e.leaving x) from funext hab]
          exact e.partialDeriv_leaving_inr hb p x
        rw [mulGradient, h5, zero_smul, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h5 : ∑ q, ‖mulGradient a (s.ψ σ) (s.grad σ) q x‖ ^ 2 =
          (∑ i, ‖mulGradient a (s.ψ σ) (s.grad σ) (j, i) x‖ ^ 2) +
            a x ^ 2 * ∑ p : Fin n × Fin 3, ‖s.grad σ (e (.inr p.1), p.2) x‖ ^ 2 := by
        rw [e.sum_coordinates]
        simp only [h4, he, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton]
      have h6 : ‖a x • s.ψ σ x‖ ^ 2 = a x ^ 2 * ‖s.ψ σ x‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h7 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖a x • s.ψ σ x‖)
      change a x ^ 2 * s.stayingDensity e E σ x + E * ‖a x • s.ψ σ x‖ ^ 2 +
        1 / 2 * ∑ i, ‖mulGradient a (s.ψ σ) (s.grad σ) (j, i) x‖ ^ 2 -
          mol.potential (pos x j) * ‖a x • s.ψ σ x‖ ^ 2 ≤
        1 / 2 * ∑ q, ‖mulGradient a (s.ψ σ) (s.grad σ) q x‖ ^ 2 +
          mol.coulombEnergy x * ‖a x • s.ψ σ x‖ ^ 2
      rw [h5, State.stayingDensity]
      rw [h6] at h7 ⊢
      linarith
  have h3 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => (h2 σ).trans' <|
    sub_le_sub_left (hV j _ _ (hs σ)) _
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  linarith


private theorem tail_bound_on_radius (mol : Molecule) {n : ℕ} {E E' : ℝ} (h : E < E')
    (hE : (E : EReal) ≤ groundEnergy mol (n + 1)) (hE' : (E' : EReal) ≤ groundEnergy mol n) :
    let δ := E' - E
    let r := Real.sqrt (δ / 12)
    let R := ionThresholdRadius mol (δ / 4)
    let C := ∑ a, mol.charge a ^ 2 / (4 * ((1/2 : ℝ) / (4 * (mol.numNuclei + 1))))
    let B := Real.exp (r * (1 + |R|))
    ∀ L > 0, ∃ K : ℝ, ∀ s : State mol (n + 1),
      ∑ j, ∑ σ, ∫ x, ‖tailWeight r L j x • s.ψ σ x‖ ^ 2 ≤ (2 / δ * (C * B ^ 2 * (n + 1))) * s.normSq + K * s.excess E := by
  intro δ r R C B L hL
  have hδ : δ = E' - E := rfl
  have hδ0 : 0 < δ := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT := threshold_bound_on_radius mol (η := δ / 4) (by linarith) hE'
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = δ / 12 := Real.sq_sqrt (by linarith)
  -- the small factor of the weights
  set M : ℝ := 2 * (n + 1) * Real.exp (r * L) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  set c := √M⁻¹
  have hc : c ^ 2 = M⁻¹ := Real.sq_sqrt (by positivity)
  refine ⟨2 / δ * M, fun s => ?_⟩
  set f : Fin (n + 1) → Config (n + 1) → ℝ := fun j x => c * tailWeight r L j x with hf
  have hfb : ∀ j, IsBoundedSmooth (f j) := fun j => isBoundedSmooth_tailWeight hr.le hL j c
  have hf2 : ∀ x, ∑ j, f j x ^ 2 ≤ 1 / 2 := fun x => by
    have h1 : ∀ j, f j x ^ 2 ≤ M⁻¹ * Real.exp (r * L) ^ 2 := fun j => by
      rw [hf, mul_pow, hc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
        (tailWeight_le hr.le hL j x) 2) (by positivity)
    refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
    push_cast
    field_simp
  obtain ⟨ha, ha'⟩ := isBoundedSmooth_remainder hfb hf2
  set a : Config (n + 1) → ℝ := fun x => √(1 - ∑ k, f k x ^ 2) with ha0
  have hsym : ∀ (π : Equiv.Perm (Fin (n + 1))) x, a (permute π x) = a x := fun π x => by
    simp only [ha0, hf, tailWeight_permute]
    rw [Equiv.sum_comp π fun k => (c * tailWeight r L k x) ^ 2]
  let g : Option (Fin (n + 1)) → Config (n + 1) → ℝ := fun o => o.elim a f
  have hg : ∀ o, IsBoundedSmooth (g o) := by
    rintro (_ | j)
    exacts [ha, hfb j]
  have hg1 : ∀ x, ∑ o, g o x ^ 2 = 1 := fun x => by
    rw [Fintype.sum_option]
    change a x ^ 2 + ∑ j, f j x ^ 2 = 1
    rw [ha0, Real.sq_sqrt (by linarith [hf2 x]), sub_add_cancel]
  -- the norms and the energies of the products
  let N : Option (Fin (n + 1)) → ℝ := fun o => ∑ σ, ∫ x, ‖g o x • s.ψ σ x‖ ^ 2
  let A : Option (Fin (n + 1)) → ℝ := fun o =>
    ∑ σ, energyForm mol (fun x => g o x • s.ψ σ x) (mulGradient (g o) (s.ψ σ) (s.grad σ))
  have hN : N none + ∑ j, N (some j) = s.normSq := by
    rw [← Fintype.sum_option (f := N), Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_finsetSum _ fun o _ =>
      ((hg o).memLp (s.hasH1Gradient σ).memLp).integrable_norm_pow two_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, hg1, one_mul]
  have hA : A none + ∑ j, A (some j) ≤ s.energy + 3 * r ^ 2 * ∑ j, N (some j) := by
    have h1 : ∑ j, N (some j) = ∑ σ, ∑ j, ∫ x, ‖f j x • s.ψ σ x‖ ^ 2 := Finset.sum_comm
    rw [← Fintype.sum_option (f := A), Finset.sum_comm, h1, Finset.mul_sum, State.energy_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [(s.hasH1Gradient σ).sum_energyForm_smul hg hg1, Fintype.sum_option]
    have h2 := sum_integral_partialDeriv_le (r := r) (s.hasH1Gradient σ).memLp ha hfb ha'
      fun j q x => by
        rw [hf, partialDeriv_const_mul (contDiff_tailWeight hL j), mul_pow, mul_pow]
        refine (mul_le_mul_of_nonneg_left (sq_partialDeriv_tailWeight_le hL j q x)
          (sq_nonneg c)).trans_eq ?_
        split_ifs <;> ring
    change _ + 1 / 2 * ((∑ q, ∫ x, ‖partialDeriv q a x • s.ψ σ x‖ ^ 2) +
      ∑ j, ∑ q, ∫ x, ‖partialDeriv q (f j) x • s.ψ σ x‖ ^ 2) ≤ _
    linarith
  have h0 : E * N none ≤ A none := by
    have h1 := (s.mul ha hsym).excess_nonneg hE
    exact sub_nonneg.1 h1
  have h1 : ∀ j, (E' - δ / 4) * N (some j) ≤ A (some j) + C * (c ^ 2 * B ^ 2 * s.normSq) := by
    intro j
    refine (hT s j (fun X => c * tailWeight r L 0 X)
      (contDiff_const.mul (contDiff_tailWeight hL 0)) (f j) (hfb j) fun x => ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC) _)
    · simp only [hf, tailWeight, powerAt, Division.pos_leaving, oneLeaves_inl]
    · rw [State.normSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
        ((s.hasH1Gradient σ).integrable_sq.const_mul _) (ae_of_all _ fun x => ?_)
      · dsimp only
        split_ifs <;> positivity
      · dsimp only
        split_ifs with hx
        · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hf, mul_pow]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Real.exp_pos _).le ((tailWeight_le_exp hr.le hL j x).trans (Real.exp_le_exp.2 ?_)) 2)
            (sq_nonneg c)) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self R]) hr.le
        · positivity
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  have h3 : ∑ j, N (some j) = c ^ 2 * ∑ j, ∑ σ, ∫ x, ‖tailWeight r L j x • s.ψ σ x‖ ^ 2 := by
    simp only [Finset.mul_sum, ← integral_const_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ =>
      integral_congr_ae (ae_of_all _ fun x => ?_)
    change ‖(c * tailWeight r L j x) • s.ψ σ x‖ ^ 2 = _
    rw [mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  set T := ∑ j, ∑ σ, ∫ x, ‖tailWeight r L j x • s.ψ σ x‖ ^ 2
  have h4 : δ / 2 * ∑ j, N (some j) ≤
      s.excess E + (n + 1) * (C * (c ^ 2 * B ^ 2 * s.normSq)) := by
    rw [State.excess, ← hN]
    rw [hr2] at hA
    rw [show E' = E + δ by rw [hδ]; ring, ← hN] at h2
    linarith
  rw [h3, hc] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / δ * M by positivity)
  have h6 : 2 / δ * M * (δ / 2 * (M⁻¹ * T)) = T := by field_simp
  rw [h6] at h5
  refine h5.trans_eq ?_
  field_simp
  ring


/-- The same ground state has a displaced exponential moment in each
coordinate once its gap to the preceding sector is bounded below. -/
theorem state_displacedTail_of_gap {mol : Molecule} {n : ℕ}
    (s : State mol (n + 1)) (hs : s.IsGround) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ((s.energy + δ : ℝ) : EReal) ≤ groundEnergy mol n)
    (j : Fin (n + 1)) (σ : Spins (n + 1)) :
    let b := Real.sqrt (δ / 12)
    let R := ionThresholdRadius mol (δ / 4)
    let C := ∑ a, mol.charge a ^ 2 / (4 * ((1/2 : ℝ) / (4 * (mol.numNuclei + 1))))
    let f := fun x => Real.exp (b * (powerAt j (1 / 2) x - (1 + |R|))) • s.ψ σ x
    MemLp f 2 volume ∧ (∫ x, ‖f x‖ ^ 2) ≤ (2 / δ) * C * (n + 1) := by
  intro b R C f
  let B := Real.exp (b * (1 + |R|))
  have hB : 0 < B := Real.exp_pos _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hPos (k : ℕ) : (0 : ℝ) < k + 1 := by positivity
  refine memLp_of_tendsto
    (u := fun (k : ℕ) x => (B⁻¹ * tailWeight b (k + 1) j x) • s.ψ σ x)
    (fun k => (isBoundedSmooth_tailWeight hb (hPos k) j B⁻¹).memLp (s.hasH1Gradient σ).memLp)
    (ae_of_all _ fun x => ?_) (fun k => ?_)
  · let t := powerAt j (1 / 2) x
    have hT : Tendsto (fun k : ℕ => t - t ^ 2 * ((k + 1 : ℝ) + t)⁻¹) atTop (𝓝 t) := by
      have h₀ : Tendsto (fun k : ℕ => t - t ^ 2 * ((k + 1 : ℝ) + t)⁻¹) atTop
          (𝓝 (t - t ^ 2 * 0)) := by
        refine tendsto_const_nhds.sub (Tendsto.const_mul _ (tendsto_inv_atTop_zero.comp ?_))
        exact tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      rwa [mul_zero, sub_zero] at h₀
    have h := (Real.continuous_exp.tendsto _).comp (Tendsto.const_mul b hT)
    have LL := Tendsto.smul_const (Tendsto.const_mul B⁻¹ h) (s.ψ σ x)
    have hf : B⁻¹ * Real.exp (b * t) = Real.exp (b * (t - (1 + |R|))) := by
      dsimp [B]
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [hf] at LL
    refine LL.congr fun k => ?_
    unfold tailWeight
    change (B⁻¹ * Real.exp (b * (t - t ^ 2 * ((k + 1 : ℝ) + t)⁻¹))) • s.ψ σ x =
      (B⁻¹ * Real.exp (b * ((k + 1 : ℝ) * t / ((k + 1 : ℝ) + t)))) • s.ψ σ x
    congr 3
    have ht : 0 < t := powerAt_pos _ _ _
    field_simp [show 0 < (k + 1 : ℝ) + t from add_pos (hPos k) ht, ne_of_gt]
    ring
  · obtain ⟨K, hK⟩ := tail_bound_on_radius (n := n) mol
      (show s.energy < s.energy + δ by linarith) hs.2.le hGap (k + 1) (hPos k)
    have hK' := hK s
    have hδ' : s.energy + δ - s.energy = δ := by ring
    have hNorm : s.normSq = 1 := hs.1
    rw [hNorm, hs.excess_eq_zero, hδ', mul_one, mul_zero, add_zero] at hK'
    change (∑ j, ∑ σ, ∫ x, ‖tailWeight b (k + 1) j x • s.ψ σ x‖ ^ 2) ≤
      2 / δ * (C * B ^ 2 * (n + 1)) at hK'
    have hj := ((Finset.single_le_sum
      (f := fun σ => ∫ x, ‖tailWeight b (k + 1) j x • s.ψ σ x‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ σ)).trans (Finset.single_le_sum
        (f := fun j => ∑ σ, ∫ x, ‖tailWeight b (k + 1) j x • s.ψ σ x‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ j))).trans hK'
    simp only [mul_smul, norm_smul (B⁻¹), Real.norm_eq_abs, abs_inv, abs_of_pos hB,
      mul_pow, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hj (sq_nonneg _)).trans_eq ?_
    field_simp [hB.ne', hδ.ne']

/-- A uniform displaced exponential bound for every spin component of
the actual two-electron ion, for equilateral geometries in a radius-D ball. -/
theorem equilateralIon_uniform_displacedTail :
    ∃ D₀ b K : ℝ, 1 ≤ D₀ ∧ 0 < b ∧ 0 ≤ K ∧ ∀ D ≥ D₀,
      ∀ (g : EquilateralTrimer D), (∀ a, ‖g.position a‖ ≤ D) →
      ∀ (ion : State g.molecule 2), ion.IsGround → ∀ j σ,
      let f := fun x => Real.exp (b * (powerAt j (1 / 2) x - (3 * D + 193))) • ion.ψ σ x
      MemLp f 2 volume ∧ (∫ x, ‖f x‖ ^ 2) ≤ K := by
  obtain ⟨D₁, _, hI⟩ := Trimer.ionization_energy_bounds (ε := 1) (by norm_num)
  let b := Real.sqrt (1 / 48)
  refine ⟨max 1 D₁, b, 384, le_max_left _ _, Real.sqrt_pos.2 (by norm_num), by norm_num,
    fun D hD g hPos ion hi j σ => ?_⟩
  obtain ⟨E, hE, hI12, -⟩ := hI D ((le_max_right _ _).trans hD) g
  have hIon : ion.energy = E 2 := EReal.coe_injective (hi.2.trans (hE 2).symm)
  have hGap : ((ion.energy + 1/4 : ℝ) : EReal) ≤ groundEnergy g.molecule 1 := by
    rw [hIon, ← hE 1, EReal.coe_le_coe_iff]
    linarith only [(abs_le.mp hI12).1]
  have hCard : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have hCast : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by exact_mod_cast hCard
  let R := ionThresholdRadius g.molecule (1 / 16)
  have hRadius : R = (∑ a, ‖g.position a‖) + 192 := by
    simp only [R, ionThresholdRadius, EquilateralTrimer.molecule, Finset.sum_add_distrib]
    norm_num [Finset.sum_const]
    change (∑ x : Fin 3, ‖g.position x‖) + ((Finset.univ : Finset (Fin 3)).card : ℝ) * 64 =
      (∑ x : Fin 3, ‖g.position x‖) + 192
    rw [hCast]
    norm_num
  have hR0 : 0 ≤ R := by rw [hRadius]; positivity
  have hR : 1 + |R| ≤ 3 * D + 193 := by
    have hSum : (∑ a, ‖g.position a‖) ≤ 3 * D := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum
        (s := (Finset.univ : Finset (Fin 3))) (f := fun a => ‖g.position a‖)
        (g := fun _ => D) (fun a _ => hPos a)
    rw [abs_of_nonneg hR0, hRadius]
    linarith
  let f := fun x => Real.exp (b * (powerAt j (1 / 2) x - (1 + |R|))) • ion.ψ σ x
  obtain ⟨hf, hF⟩ := state_displacedTail_of_gap ion hi (δ := 1 / 4) (by norm_num) hGap j σ
  have hf' : MemLp f 2 volume := by
    simpa only [f, b, R, show (1 / 4 : ℝ) / 12 = 1 / 48 by norm_num,
      show (1 / 4 : ℝ) / 4 = 1 / 16 by norm_num] using hf
  have hF' : (∫ x, ‖f x‖ ^ 2) ≤ 384 := by
    convert hF using 1
    · norm_num [f, b, R]
    · simp only [EquilateralTrimer.molecule]
      norm_num [Finset.sum_const]
      change (384 : ℝ) = 8 * (((Finset.univ : Finset (Fin 3)).card : ℝ) * 8) * 2
      rw [hCast]
      norm_num
  let v := fun x => Real.exp (b * (powerAt j (1 / 2) x - (3 * D + 193))) • ion.ψ σ x
  have hDom (x : Config 2) : ‖v x‖ ≤ ‖f x‖ := by
    simp only [v, f, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    gcongr
  have hV : MemLp v 2 volume := hf'.mono
    ((Real.continuous_exp.comp
      (continuous_const.mul ((contDiff_powerAt j _).continuous.sub continuous_const))).aestronglyMeasurable.smul
      (ion.hasH1Gradient σ).memLp.aestronglyMeasurable) (ae_of_all _ hDom)
  exact ⟨hV, (integral_mono (hV.integrable_norm_pow two_ne_zero)
    (hf'.integrable_norm_pow two_ne_zero) fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (hDom x) 2).trans hF'⟩

/-- The centered equilateral ion's first coordinate moments in L² grow
at most linearly in the separation, uniformly over all its ground states. -/
theorem equilateralIon_uniform_firstMoment :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 0 ≤ C ∧ ∀ D ≥ D₀, ∀ (g : EquilateralTrimer D),
      (∀ a, ‖g.position a‖ ≤ D) → ∀ (ion : State g.molecule 2), ion.IsGround → ∀ j σ,
      let u := fun x => ‖pos x j‖ • ion.ψ σ x
      MemLp u 2 volume ∧ (∫ x, ‖u x‖ ^ 2) ≤ C * D ^ 2 := by
  obtain ⟨D₀, b, K, hD₀, hb, hK, hT⟩ := equilateralIon_uniform_displacedTail
  refine ⟨D₀, 2 * (196 ^ 2 + b⁻¹ ^ 2 * K), hD₀, by positivity,
    fun D hD g hNuc ion hi j σ => ?_⟩
  have hD₁ : 1 ≤ D := hD₀.trans hD
  let T := 3 * D + 193
  let v := fun x : Config 2 => Real.exp (b * (powerAt j (1 / 2) x - T)) • ion.ψ σ x
  let u := fun x : Config 2 => ‖pos x j‖ • ion.ψ σ x
  let S := fun x : Config 2 => T * ‖ion.ψ σ x‖ + b⁻¹ * ‖v x‖
  obtain ⟨hv, hV⟩ := hT D hD g hNuc ion hi j σ
  have hψ := (ion.hasH1Gradient σ).memLp
  have hS : MemLp S 2 volume := (hψ.norm.const_mul T).add (hv.norm.const_mul b⁻¹)
  have hT0 : 0 ≤ T := by dsimp [T]; linarith
  have hDom (x : Config 2) : ‖u x‖ ≤ S x := by
    have hExp := Real.add_one_le_exp (b * (powerAt j (1 / 2) x - T))
    have hp : ‖pos x j‖ ≤ T + b⁻¹ * Real.exp (b * (powerAt j (1 / 2) x - T)) := by
      refine (norm_pos_le_half x j).trans ?_
      have h := (le_div_iff₀ hb).mpr
        (show (powerAt j (1 / 2) x - T) * b ≤ Real.exp (b * (powerAt j (1 / 2) x - T))
          by nlinarith only [hExp])
      rw [div_eq_inv_mul (Real.exp (b * (powerAt j (1 / 2) x - T))) b] at h
      linarith only [h]
    simp only [S, u, v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (pos x j)),
      Real.abs_exp]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (by ring)
  have hu : MemLp u 2 volume := hS.mono
    ((continuous_pos j).norm.aestronglyMeasurable.smul hψ.aestronglyMeasurable)
    (ae_of_all _ fun x => (hDom x).trans (Real.le_norm_self _))
  have hψ₁ : (∫ x, ‖ion.ψ σ x‖ ^ 2) ≤ 1 := by
    calc
      _ ≤ ion.normSq := Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ σ)
      _ = _ := hi.1
  have hSsq : (∫ x, ‖u x‖ ^ 2) ≤
      2 * (T ^ 2 * (∫ x, ‖ion.ψ σ x‖ ^ 2) + b⁻¹ ^ 2 * ∫ x, ‖v x‖ ^ 2) := by
    have h1 := (hψ.integrable_norm_pow two_ne_zero).const_mul (T ^ 2)
    have h2 := (hv.integrable_norm_pow two_ne_zero).const_mul (b⁻¹ ^ 2)
    have h := integral_mono (hu.integrable_norm_pow two_ne_zero)
      ((h1.add h2).const_mul 2) fun x => by
        have hx := pow_le_pow_left₀ (norm_nonneg _) (hDom x) 2
        exact hx.trans (by
          simp only [S, Pi.add_apply]
          nlinarith only [sq_nonneg (T * ‖ion.ψ σ x‖ - b⁻¹ * ‖v x‖)])
    simpa only [integral_const_mul, integral_add h1 h2, Pi.add_apply] using h
  refine ⟨hu, hSsq.trans ?_⟩
  have hTD : T ≤ 196 * D := by dsimp [T]; linarith
  have hTS := pow_le_pow_left₀ hT0 hTD 2
  have hK' : K ≤ K * D ^ 2 := by
    exact le_mul_of_one_le_right hK (one_le_pow₀ hD₁)
  have hBound : 2 * (T ^ 2 * (∫ x, ‖ion.ψ σ x‖ ^ 2) + b⁻¹ ^ 2 * ∫ x, ‖v x‖ ^ 2) ≤
      2 * ((196 * D) ^ 2 * 1 + b⁻¹ ^ 2 * (K * D ^ 2)) := by
    gcongr
    exact hV.trans hK'
  exact hBound.trans_eq (by ring)

end MolecularGround.Fractional.ReciprocalCrossing
