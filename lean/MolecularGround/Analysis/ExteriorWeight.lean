module

public import MolecularGround.Analysis.ExteriorEstimate

/-!
# Exponential weights for one electron

The weight `e^{t⟨y⟩/(1 + s⟨y⟩)}` with `⟨y⟩ = √(1 + |y|²)` is bounded for `s > 0` and its logarithm
has a gradient of length at most `t`. In the limit `s → 0` the estimate outside a ball gives the
weight `e^{t|y|}` for every function in `H²` for which `(h - L) u` has it
(`exists_weighted_bound`), if `t²/2 < -L`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

namespace ExteriorWeight

/-- The length `⟨y⟩ = √(1 + |y|²)`. -/
def bracket (y : R3) : ℝ := √(1 + ‖y‖ ^ 2)

lemma bracket_pos (y : R3) : 0 < bracket y := Real.sqrt_pos.2 (by positivity)

lemma norm_le_bracket (y : R3) : ‖y‖ ≤ bracket y := Real.le_sqrt_of_sq_le (by linarith)

lemma bracket_le (y : R3) : bracket y ≤ 1 + ‖y‖ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg y]⟩

lemma hasFDerivAt_bracket (y : R3) :
    HasFDerivAt bracket ((bracket y)⁻¹ • innerSL ℝ y) y := by
  have h1 : HasFDerivAt (fun y : R3 => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1
  refine (h1.sqrt (by positivity)).congr_fderiv ?_
  have h2 := bracket_pos y
  rw [← bracket]
  ext v
  simp only [nsmul_eq_mul, smul_apply, smul_eq_mul, Nat.cast_ofNat]
  field_simp

lemma contDiff_bracket : ContDiff ℝ ∞ bracket :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity

/-- The bounded weight `e^{t⟨y⟩/(1 + s⟨y⟩)}`. -/
def weight (t s : ℝ) (y : R3) : ℝ := Real.exp (t * (bracket y / (1 + s * bracket y)))

variable {t s : ℝ}

lemma weight_pos (t s : ℝ) (y : R3) : 0 < weight t s y := Real.exp_pos _

lemma weight_le (ht : 0 ≤ t) (hs : 0 ≤ s) (y : R3) :
    weight t s y ≤ Real.exp t * Real.exp (t * ‖y‖) := by
  have h1 := bracket_pos y
  have h2 : bracket y / (1 + s * bracket y) ≤ 1 + ‖y‖ :=
    (div_le_self h1.le (by nlinarith [mul_nonneg hs h1.le])).trans (bracket_le y)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

lemma tendsto_weight (t : ℝ) (y : R3) :
    Tendsto (fun k : ℕ => weight t (1 / (k + 1)) y) atTop (𝓝 (Real.exp (t * bracket y))) := by
  refine (Real.continuous_exp.tendsto _).comp (Tendsto.const_mul t ?_)
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (bracket y)
  have h2 := (tendsto_const_nhds (x := bracket y)).div (h1.const_add 1) (by simp)
  simp only [zero_mul, add_zero, div_one] at h2
  exact h2

lemma partialDeriv_weight (hs : 0 ≤ s) (i : Fin 3) (y : R3) :
    partialDeriv i (weight t s) y =
      weight t s y * (t / (1 + s * bracket y) ^ 2 * ((bracket y)⁻¹ * y i)) := by
  have h1 := bracket_pos y
  have h0 : 1 + s * bracket y ≠ 0 := by positivity
  have h2 : HasDerivAt (fun r => Real.exp (t * (r / (1 + s * r))))
      (weight t s y * (t / (1 + s * bracket y) ^ 2)) (bracket y) := by
    have h3 := (((hasDerivAt_id (bracket y)).div
      (((hasDerivAt_id (bracket y)).const_mul s).const_add 1) h0).const_mul t).exp
    refine h3.congr_deriv ?_
    simp only [id, weight]
    congr 1
    field_simp
    ring
  have h3 := (h2.comp_hasFDerivAt y (hasFDerivAt_bracket y)).fderiv
  rw [partialDeriv]
  refine (congrArg (· (EuclideanSpace.single i 1)) h3).trans ?_
  have h4 : ⟪y, EuclideanSpace.single i 1⟫_ℝ = y i := by
    simp [EuclideanSpace.inner_single_right]
  simp only [smul_apply, innerSL_apply_apply, h4, smul_eq_mul]
  ring

lemma sum_sq_partialDeriv_weight_le (hs : 0 ≤ s) (y : R3) :
    ∑ i, partialDeriv i (weight t s) y ^ 2 ≤ t ^ 2 * weight t s y ^ 2 := by
  have h1 := bracket_pos y
  have h2 : (bracket y)⁻¹ ^ 2 * ∑ i, y i ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← mul_pow, inv_mul_eq_div]
    exact pow_le_one₀ (by positivity) ((div_le_one h1).2 (norm_le_bracket y))
  have h3 : (1 / (1 + s * bracket y) ^ 2) ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (one_le_pow₀ ?_))
    nlinarith [mul_nonneg hs h1.le]
  calc _ = t ^ 2 * weight t s y ^ 2 *
        ((1 / (1 + s * bracket y) ^ 2) ^ 2 * ((bracket y)⁻¹ ^ 2 * ∑ i, y i ^ 2)) := by
        simp only [partialDeriv_weight hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) 
      ((mul_le_mul h3 h2 (by positivity) zero_le_one).trans_eq (one_mul 1))

lemma isBoundedSmooth_weight (ht : 0 ≤ t) (hs : 0 < s) : IsBoundedSmooth (weight t s) := by
  have h1 : ∀ y, weight t s y ≤ Real.exp (t * s⁻¹) := fun y => by
    have h2 := bracket_pos y
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ht)
    rw [div_le_iff₀ (by positivity)]
    have h3 : s⁻¹ * (s * bracket y) = bracket y := by field_simp
    nlinarith [inv_pos.2 hs]
  refine ⟨?_, ⟨Real.exp (t * s⁻¹), fun y => ?_⟩, ⟨t * Real.exp (t * s⁻¹), fun i y => ?_⟩⟩
  · exact (contDiff_const.mul (contDiff_bracket.div (contDiff_const.add
      (contDiff_const.mul contDiff_bracket)) fun y => by
        have := bracket_pos y
        positivity)).exp
  · rw [abs_of_pos (weight_pos t s y)]
    exact h1 y
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 y) ht)
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg ht (weight_pos t s y).le)
    rw [mul_pow]
    exact (Finset.single_le_sum (f := fun i => partialDeriv i (weight t s) y ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans (sum_sq_partialDeriv_weight_le hs.le y)

end ExteriorWeight

section Bounds

variable {L t : ℝ}

lemma integral_sq_norm_add_le {f f' : R3 → ℂ} (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) :
    ∫ y, ‖f y + f' y‖ ^ 2 ≤ 2 * (∫ y, ‖f y‖ ^ 2) + 2 * ∫ y, ‖f' y‖ ^ 2 := by
  have i1 := (hf.integrable_norm_pow two_ne_zero).const_mul 2
  have i2 := (hf'.integrable_norm_pow two_ne_zero).const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono ((hf.add hf').integrable_norm_pow two_ne_zero) (i1.add i2) fun y => ?_
  have h1 := norm_add_le (f y) (f' y)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖f y‖ - ‖f' y‖)]

/-- The estimate outside a ball for the function, its gradient and its Laplacian. -/
lemma exists_exterior_estimate_laplacian (mol : Molecule) (h : t ^ 2 / 2 < -L) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ {u l : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, HasH2Laplacian u g l →
      ∀ {a : R3 → ℝ}, IsBoundedSmooth a →
        (∀ y, ∑ i, partialDeriv i a y ^ 2 ≤ t ^ 2 * a y ^ 2) →
        (∫ y, ‖a y • u y‖ ^ 2) + (∑ i, ∫ y, ‖a y • g i y‖ ^ 2) + ∫ y, ‖a y • l y‖ ^ 2 ≤
          C * ((∫ y, ‖a y • mol.residual L u l y‖ ^ 2) +
            ∫ y in Metric.ball 0 R, ‖a y • u y‖ ^ 2) := by
  obtain ⟨C, R, hC, h1⟩ := exists_exterior_estimate mol h
  obtain ⟨V, hV, h2⟩ := exists_potential_bound mol
  refine ⟨(3 + 2 * t ^ 2 + 16 * V + 16 * L ^ 2) * C + 16, R, by positivity,
    fun {u l g} hu {a} ha hat => ?_⟩
  have hw := hu.hasH1Gradient.mul ha
  have hr := ha.memLp (hu.memLp_residual mol L)
  have h3 := h1 L le_rfl hu ha hat
  obtain ⟨m4, h4⟩ := h2 ℂ _ _ hw
  have h5 := ha.sum_integral_sq_le hu.hasH1Gradient.memLp hat
  have h6 : ∑ i, ∫ y, ‖a y • g i y‖ ^ 2 ≤ 2 * (∑ i, ∫ y, ‖mulGradient a u g i y‖ ^ 2) +
      2 * ∑ i, ∫ y, ‖partialDeriv i a y • u y‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h7 := integral_sq_norm_add_le (hw.memLp_gradient i)
      (ha.memLp_deriv hu.hasH1Gradient.memLp i).neg
    simp only [Pi.neg_apply, norm_neg] at h7
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans_le h7
    simp [mulGradient]
  have h7 : ∫ y, ‖a y • l y‖ ^ 2 ≤ 16 * (∫ y, ‖a y • mol.residual L u l y‖ ^ 2) +
      16 * (∫ y, ‖mol.potential y • a y • u y‖ ^ 2) + 16 * (L ^ 2 * ∫ y, ‖a y • u y‖ ^ 2) := by
    have h8 := integral_sq_norm_add_le (hr.const_smul (-2 : ℝ))
      ((m4.add (hw.memLp.const_smul L)).const_smul (-2 : ℝ))
    have h9 := integral_sq_norm_add_le m4 (hw.memLp.const_smul L)
    simp only [Pi.smul_apply, Pi.add_apply, norm_smul (-2 : ℝ), norm_smul L, mul_pow,
      integral_const_mul, Real.norm_eq_abs, sq_abs] at h8 h9
    have h10 : ∫ y, ‖a y • l y‖ ^ 2 = ∫ y, ‖(-2 : ℝ) • a y • mol.residual L u l y +
        (-2 : ℝ) • (mol.potential y • a y • u y + L • a y • u y)‖ ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Molecule.residual]
      congr 2
      module
    rw [h10]
    have h11 : 0 ≤ ∫ y, ‖a y • mol.residual L u l y‖ ^ 2 := by positivity
    linarith
  have hG : 0 ≤ ∑ i, ∫ y, ‖mulGradient a u g i y‖ ^ 2 := by positivity
  have hW : 0 ≤ ∫ y, ‖a y • u y‖ ^ 2 := by positivity
  have hJ : 0 ≤ ∫ y in Metric.ball 0 R, ‖a y • u y‖ ^ 2 := by positivity
  generalize ∫ y, ‖a y • u y‖ ^ 2 = W at *
  generalize ∑ i, ∫ y, ‖mulGradient a u g i y‖ ^ 2 = G at *
  generalize ∫ y in Metric.ball 0 R, ‖a y • u y‖ ^ 2 = J at *
  generalize ∫ y, ‖a y • mol.residual L u l y‖ ^ 2 = S at *
  have h8 : (3 + 2 * t ^ 2 + 16 * V + 16 * L ^ 2) * (G + W) ≤
      (3 + 2 * t ^ 2 + 16 * V + 16 * L ^ 2) * (C * (S + J)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h9 : 0 ≤ t ^ 2 * G := by positivity
  have h10 : 0 ≤ V * W := by positivity
  have h11 : 0 ≤ L ^ 2 * G := by positivity
  linarith

/-- Bounds for the weights `e^{t⟨y⟩/(1 + s⟨y⟩)}` give the bound for `e^{t|y|}`. -/
lemma memLp_exp_of_weight {f : R3 → ℂ} (ht : 0 ≤ t) (hf : MemLp f 2 volume) {D : ℝ}
    (hD : ∀ s > 0, ∫ y, ‖ExteriorWeight.weight t s y • f y‖ ^ 2 ≤ D) :
    MemLp (fun y => Real.exp (t * ‖y‖) • f y) 2 volume ∧
      ∫ y, ‖Real.exp (t * ‖y‖) • f y‖ ^ 2 ≤ D := by
  have hs : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  obtain ⟨h1, h2⟩ := memLp_of_tendsto
    (fun k => (ExteriorWeight.isBoundedSmooth_weight ht (hs k)).memLp hf)
    (ae_of_all _ fun y => (ExteriorWeight.tendsto_weight t y).smul_const (f y))
    fun k => hD _ (hs k)
  have h3 : ∀ y, ‖Real.exp (t * ‖y‖) • f y‖ ≤ ‖Real.exp (t * ExteriorWeight.bracket y) • f y‖ :=
    fun y => by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (ExteriorWeight.norm_le_bracket y) ht)) (norm_nonneg _)
  have h4 : MemLp (fun y => Real.exp (t * ‖y‖) • f y) 2 volume :=
    h1.mono ((by fun_prop : Continuous fun y : R3 => Real.exp (t * ‖y‖)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (ae_of_all _ h3)
  exact ⟨h4, (integral_mono (h4.integrable_norm_pow two_ne_zero)
    (h1.integrable_norm_pow two_ne_zero) fun y =>
      pow_le_pow_left₀ (norm_nonneg _) (h3 y) 2).trans h2⟩

/-- **The exponential weight.** Let `t²/2 < -L`. If `(h - L) u` has the weight `e^{t|y|}`, then `u`,
its gradient and its Laplacian have it too. -/
theorem exists_weighted_bound (mol : Molecule) (ht : 0 ≤ t) (h : t ^ 2 / 2 < -L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u l : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, HasH2Laplacian u g l →
      MemLp (fun y => Real.exp (t * ‖y‖) • mol.residual L u l y) 2 volume →
      ∀ f, (f = u ∨ (∃ i, f = g i) ∨ f = l) →
        MemLp (fun y => Real.exp (t * ‖y‖) • f y) 2 volume ∧
          ∫ y, ‖Real.exp (t * ‖y‖) • f y‖ ^ 2 ≤
            C * ((∫ y, ‖Real.exp (t * ‖y‖) • mol.residual L u l y‖ ^ 2) + ∫ y, ‖u y‖ ^ 2) := by
  obtain ⟨C, R, hC, h1⟩ := exists_exterior_estimate_laplacian mol h
  set K : ℝ := (Real.exp t * Real.exp (t * |R|)) ^ 2
  refine ⟨C * K, by positivity, fun {u l g} hu hr f hf => ?_⟩
  have hum := hu.hasH1Gradient.memLp
  have hK : Real.exp t ^ 2 ≤ K :=
    pow_le_pow_left₀ (Real.exp_pos _).le (le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp (by positivity))) 2
  refine memLp_exp_of_weight ht ?_ fun s hs => ?_
  · rcases hf with rfl | ⟨i, rfl⟩ | rfl
    exacts [hum, hu.hasH1Gradient.memLp_gradient i, hu.memLp_laplacian]
  have ha := ExteriorWeight.isBoundedSmooth_weight ht hs
  have h2 := h1 hu ha (ExteriorWeight.sum_sq_partialDeriv_weight_le hs.le)
  have hw := ExteriorWeight.weight_le ht hs.le
  have hp := ExteriorWeight.weight_pos t s
  set a := ExteriorWeight.weight t s
  have h3 : ∫ y, ‖a y • mol.residual L u l y‖ ^ 2 ≤
      K * ∫ y, ‖Real.exp (t * ‖y‖) • mol.residual L u l y‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono ((ha.memLp (hu.memLp_residual mol L)).integrable_norm_pow two_ne_zero)
      ((hr.integrable_norm_pow two_ne_zero).const_mul _) fun y => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
    simp only [norm_smul, Real.norm_eq_abs, Real.abs_exp, abs_of_pos (hp y), ← mul_pow, ← mul_assoc]
    have := hp y
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hw y) (norm_nonneg _)) 2
  have h4 : ∫ y in Metric.ball 0 R, ‖a y • u y‖ ^ 2 ≤ K * ∫ y, ‖u y‖ ^ 2 := by
    have i1 := (hum.integrable_norm_pow two_ne_zero).const_mul K
    rw [← integral_const_mul]
    refine (setIntegral_mono_on ((ha.memLp hum).integrable_norm_pow two_ne_zero).integrableOn
      i1.integrableOn measurableSet_ball fun y hy => ?_).trans
        (setIntegral_le_integral i1 (ae_of_all _ fun y => by positivity))
    have h5 : ‖y‖ ≤ |R| := (mem_ball_zero_iff.1 hy).le.trans (le_abs_self R)
    have := hp y
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos this]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ this.le ((hw y).trans ?_) 2) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 ht))
      (Real.exp_pos _).le
  have h5 : (∫ y, ‖a y • u y‖ ^ 2) + (∑ i, ∫ y, ‖a y • g i y‖ ^ 2) + ∫ y, ‖a y • l y‖ ^ 2 ≤
      C * K * ((∫ y, ‖Real.exp (t * ‖y‖) • mol.residual L u l y‖ ^ 2) + ∫ y, ‖u y‖ ^ 2) := by
    refine h2.trans ?_
    rw [mul_assoc, mul_add K]
    exact mul_le_mul_of_nonneg_left (add_le_add h3 h4) hC
  refine le_trans ?_ h5
  have h6 : 0 ≤ ∫ y, ‖a y • u y‖ ^ 2 := by positivity
  have h7 : 0 ≤ ∫ y, ‖a y • l y‖ ^ 2 := by positivity
  have h8 : ∀ i, 0 ≤ ∫ y, ‖a y • g i y‖ ^ 2 := fun i => by positivity
  have h9 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h8 i
  rcases hf with rfl | ⟨i, rfl⟩ | rfl
  · linarith
  · have h10 := Finset.single_le_sum (fun i _ => h8 i) (Finset.mem_univ i)
    linarith
  · linarith

end Bounds

end MolecularGround
