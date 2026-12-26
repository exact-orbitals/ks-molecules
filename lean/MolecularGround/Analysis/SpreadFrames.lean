module

public import MolecularGround.Analysis.Waves
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Unit vectors that spread a density over many orbitals

For an integrable function `σ` there are finitely many smooth bounded functions `a p` with
`∑ (a p)² = 1` such that the functions `√σ a p` have a Gram matrix of norm at most one
(`exists_spread_frame`). They are waves with many high frequencies, and the Gram matrix is nearly
diagonal by the lemma of Riemann and Lebesgue.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace FourierTransform Real

@[expose] public section

namespace MolecularGround

/-- **The lemma of Riemann and Lebesgue for waves.** -/
lemma tendsto_integral_wave_mul {σ : R3 → ℝ} (hσ : Integrable σ) (θ : ℝ) :
    Tendsto (fun κ : R3 => ∫ y, wave κ θ y * σ y) (cocompact R3) (𝓝 0) := by
  have h1 := tendsto_integral_exp_inner_smul_cocompact (V := R3) fun y => (σ y : ℂ)
  have h2 : Tendsto (fun κ : R3 => (-(2 * π)⁻¹ : ℝ) • κ) (cocompact R3) (cocompact R3) :=
    (Homeomorph.smulOfNeZero (-(2 * π)⁻¹ : ℝ)
      (by simp [Real.pi_ne_zero])).isClosedEmbedding.tendsto_cocompact
  have h3 := (Complex.continuous_re.tendsto _).comp
    ((h1.comp h2).const_mul (Complex.exp (θ * Complex.I)))
  simp only [mul_zero, Complex.zero_re] at h3
  refine h3.congr fun κ => ?_
  have h4 : ∀ y, Complex.exp (θ * Complex.I) *
      (𝐞 (-⟪y, (-(2 * π)⁻¹ : ℝ) • κ⟫_ℝ) • (σ y : ℂ)) =
      Complex.exp ((⟪κ, y⟫_ℝ + θ : ℝ) * Complex.I) * σ y := fun y => by
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
      real_inner_smul_right, real_inner_comm]
    congr 2
    push_cast
    field_simp
    ring
  have i1 : Integrable fun y => Complex.exp ((⟪κ, y⟫_ℝ + θ : ℝ) * Complex.I) * (σ y : ℂ) :=
    hσ.ofReal.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun y => by
      rw [Complex.norm_exp_ofReal_mul_I])
  simp only [Function.comp_apply]
  rw [← integral_const_mul]
  simp only [h4]
  rw [← RCLike.re_eq_complex_re, ← integral_re i1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [RCLike.re_eq_complex_re, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  rfl

/-- The product of two waves. -/
lemma wave_mul_wave (κ κ' : R3) (θ θ' : ℝ) (y : R3) :
    wave κ θ y * wave κ' θ' y =
      (wave (κ - κ') (θ - θ') y + wave (κ + κ') (θ + θ') y) / 2 := by
  have h1 := Real.cos_add (⟪κ, y⟫_ℝ + θ) (⟪κ', y⟫_ℝ + θ')
  have h2 := Real.cos_sub (⟪κ, y⟫_ℝ + θ) (⟪κ', y⟫_ℝ + θ')
  simp only [wave, inner_sub_left, inner_add_left]
  rw [show ⟪κ, y⟫_ℝ - ⟪κ', y⟫_ℝ + (θ - θ') = ⟪κ, y⟫_ℝ + θ - (⟪κ', y⟫_ℝ + θ') by ring,
    show ⟪κ, y⟫_ℝ + ⟪κ', y⟫_ℝ + (θ + θ') = ⟪κ, y⟫_ℝ + θ + (⟪κ', y⟫_ℝ + θ') by ring, h1, h2]
  ring

/-- **A frame that spreads `σ`.** -/
lemma exists_spread_frame {σ : R3 → ℝ} (hσ : Integrable σ) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → R3 → ℝ) (L : ℝ), (∀ p, ContDiff ℝ ∞ (a p)) ∧
      (∀ x, ∑ p, a p x ^ 2 = 1) ∧ (∀ p c x, |partialDeriv c (a p) x| ≤ L) ∧
      ∀ c : κ → ℝ, ∫ x, σ x * (∑ p, c p * a p x) ^ 2 ≤ ∑ p, c p ^ 2 := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_ge (|∫ x, σ x| + 1)
  have hM0 : (0 : ℝ) < M := by linarith [abs_nonneg (∫ x, σ x)]
  let b : R3 := EuclideanSpace.single 0 1
  have hb : b ≠ 0 := by simp [b]
  let k : Fin M × Fin 2 → ℝ := fun p => (p.1 : ℝ) + 1
  let θ : Fin 2 → ℝ := fun s => s * (π / 2)
  let F : ℝ → Fin M × Fin 2 → R3 → ℝ := fun K p => wave (K • k p • b) (θ p.2)
  have hF1 : ∀ K p x, |F K p x| ≤ 1 := fun K p x => abs_wave_le _ _ _
  have hFc : ∀ K p, Continuous (F K p) := fun K p => (contDiff_wave _ _).continuous
  have h0 : ∀ (r : ℝ) (t : ℝ), r ≠ 0 →
      Tendsto (fun K : ℝ => ∫ y, wave (K • r • b) t y * σ y) atTop (𝓝 0) := fun r t hr => by
    refine (tendsto_integral_wave_mul hσ t).comp ?_
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_smul _ (r • b)]
    exact tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.2 (smul_ne_zero hr hb))
  have h1 : ∀ p q, Tendsto (fun K => ∫ x, F K p x * F K q x * σ x) atTop
      (𝓝 (if p = q then (∫ x, σ x) / 2 else 0)) := fun p q => by
    have iw : ∀ κ t, Integrable fun x => wave κ t x * σ x := fun κ t =>
      hσ.bdd_mul (c := 1) (contDiff_wave κ t).continuous.aestronglyMeasurable
        (ae_of_all _ (abs_wave_le κ t))
    have e1 : ∀ K, ∫ x, F K p x * F K q x * σ x =
        ((∫ x, wave (K • (k p - k q) • b) (θ p.2 - θ q.2) x * σ x) +
          ∫ x, wave (K • (k p + k q) • b) (θ p.2 + θ q.2) x * σ x) / 2 := fun K => by
      rw [← integral_add (iw _ _) (iw _ _), ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [F, wave_mul_wave, ← smul_sub, ← smul_add, ← sub_smul, ← add_smul]
      ring
    simp only [e1]
    have h2 := h0 (k p + k q) (θ p.2 + θ q.2) (by positivity)
    by_cases h3 : p.1 = q.1
    · have h4 : k p - k q = 0 := by simp [k, h3]
      have h5 : ∀ (K : ℝ) x, wave (K • (0 : ℝ) • b) (θ p.2 - θ q.2) x =
          Real.cos (θ p.2 - θ q.2) := fun K x => by simp [wave]
      simp only [h4, h5, integral_const_mul]
      have h6 : Real.cos (θ p.2 - θ q.2) = if p = q then 1 else 0 := by
        by_cases h7 : p.2 = q.2
        · simp [h7, Prod.ext_iff, h3]
        · rw [ite_eq_right fun h => h7 (congrArg Prod.snd h)]
          generalize p.2 = i at *
          generalize q.2 = j at *
          fin_cases i <;> fin_cases j <;> simp_all [θ]
      rw [h6]
      have h7 := (h2.const_add ((if p = q then 1 else 0) * ∫ x, σ x)).div_const 2
      refine h7.trans_eq (congrArg 𝓝 ?_)
      split_ifs <;> ring
    · have h4 : k p - k q ≠ 0 := fun h => h3 (Fin.ext (by
        have : ((p.1 : ℕ) : ℝ) = (q.1 : ℕ) := by simp only [k] at h; linarith
        exact_mod_cast this))
      have h5 := ((h0 _ (θ p.2 - θ q.2) h4).add h2).div_const 2
      rw [ite_eq_right fun h => h3 (congrArg Prod.fst h)]
      simpa using h5
  have h2 : ∀ᶠ K in atTop, ∀ p q,
      |(∫ x, F K p x * F K q x * σ x) - if p = q then (∫ x, σ x) / 2 else 0| < 1 / 4 :=
    eventually_all.2 fun p => eventually_all.2 fun q => by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 (h1 p q)) (1 / 4) (by norm_num)
  obtain ⟨K, hK⟩ := h2.exists
  have hr : (√(M : ℝ))⁻¹ ^ 2 = (M : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hM0.le]
  refine ⟨Fin M × Fin 2, inferInstance, fun p x => (√(M : ℝ))⁻¹ * F K p x,
    ∑ p, (√(M : ℝ))⁻¹ * size (K • k p • b), fun p => contDiff_const.mul (contDiff_wave _ _),
    fun x => ?_, fun p c x => ?_, fun c => ?_⟩
  · simp only [mul_pow, hr, ← Finset.mul_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h3 : ∀ j : Fin M, F K (j, 0) x ^ 2 + F K (j, 1) x ^ 2 = 1 := fun j => by
      simp only [F, wave, θ, k]
      simp [Real.cos_add_pi_div_two]
    simp only [h3]
    simp [hM0.ne']
  · have h3 : partialDeriv c (fun x => (√(M : ℝ))⁻¹ * F K p x) x =
        (√(M : ℝ))⁻¹ * partialDeriv c (F K p) x := by
      rw [partialDeriv, partialDeriv,
        fderiv_const_mul ((contDiff_wave _ _).differentiable (by simp) x)]
      rfl
    rw [h3, partialDeriv_wave, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√(M : ℝ))⁻¹)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Finset.single_le_sum (f := fun p => (√(M : ℝ))⁻¹ * size (K • k p • b))
        (fun p _ => mul_nonneg (by positivity) (size_nonneg _)) (Finset.mem_univ p))
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le _ _ _)).trans ?_
    exact Finset.single_le_sum (f := fun c => |(K • k p • b) c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ c)
  · have i1 : ∀ p q, Integrable fun x => F K p x * F K q x * σ x := fun p q =>
      hσ.bdd_mul (c := 1) ((hFc K p).mul (hFc K q)).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hF1 K p x)).trans (hF1 K q x))
    have e1 : ∀ x, σ x * (∑ p, c p * ((√(M : ℝ))⁻¹ * F K p x)) ^ 2 =
        ∑ p, ∑ q, (M : ℝ)⁻¹ * (c p * c q) * (F K p x * F K q x * σ x) := fun x => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hr]
      ring
    simp only [e1]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (i1 p q).const_mul _]
    have e2 : ∀ p, ∫ x, ∑ q, (M : ℝ)⁻¹ * (c p * c q) * (F K p x * F K q x * σ x) =
        ∑ q, (M : ℝ)⁻¹ * (c p * c q) * ∫ x, F K p x * F K q x * σ x := fun p => by
      rw [integral_finsetSum _ fun q _ => (i1 p q).const_mul _]
      simp only [integral_const_mul]
    simp only [e2]
    have h3 : ∀ p q, (M : ℝ)⁻¹ * (c p * c q) * (∫ x, F K p x * F K q x * σ x) ≤
        (M : ℝ)⁻¹ * (c p * c q) * (if p = q then (∫ x, σ x) / 2 else 0) +
          (M : ℝ)⁻¹ * ((c p ^ 2 + c q ^ 2) / 8) := fun p q => by
      have h4 := abs_lt.1 (hK p q)
      have h5 : c p * c q * ((∫ x, F K p x * F K q x * σ x) -
          if p = q then (∫ x, σ x) / 2 else 0) ≤ (c p ^ 2 + c q ^ 2) / 8 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have h6 : |c p * c q| ≤ (c p ^ 2 + c q ^ 2) / 2 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (c p + c q), sq_nonneg (c p - c q)]
        refine (mul_le_mul h6 (hK p q).le (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hM0.le)
      linarith
    refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h3 p q).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    have h4 : ∑ p, (M : ℝ)⁻¹ * (c p * c p) * ((∫ x, σ x) / 2) =
        (M : ℝ)⁻¹ * ((∫ x, σ x) / 2) * ∑ p, c p ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h4]
    set S := ∑ p, c p ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun p _ => sq_nonneg _
    have h5 : (∫ x, σ x) ≤ M := by linarith [le_abs_self (∫ x, σ x)]
    have h6 : (M : ℝ)⁻¹ * ((∫ x, σ x) / 2) ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hM0]
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hS
    refine (add_le_add_left h7 _).trans (le_of_eq ?_)
    push_cast
    field_simp
    ring

end MolecularGround
