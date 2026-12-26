module

public import MolecularGround.Analysis.HomogeneousExpansion
public import MolecularGround.Analysis.MomentSize

/-!
# The expansion of the moments of an eigenfunction for large `κ`

Let `u = ∑ₙ gₙ` be the expansion of a function in a level at the origin. Then its moments have
the asymptotic expansion `∑ₙ Cₙ κ^{-(i + j + k + q + 2 + n)}`, where `Cₙ` is the integral of
`e^{-|y|} |y|^{q-1} ξ^i η^j t^k gₙ` (`IsInLevel.exists_moment_series`).
-/

open MeasureTheory Filter Topology Set Metric

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r : ℝ}

/-- The first coefficient of an asymptotic series that is not known to vanish is a limit. -/
lemma tendsto_of_series {f : ℝ → ℂ} {c : ℕ → ℂ} {e : ℕ}
    (h : ∀ M, ∃ B, ∀ κ : ℝ, 1 ≤ κ → ‖f κ - ∑ n ∈ Finset.range M, c n * (κ⁻¹ : ℝ) ^ (e + n)‖ ≤
      B * κ⁻¹ ^ (e + M)) {n : ℕ} (h0 : ∀ m < n, c m = 0) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ (e + n) * f κ) atTop (𝓝 (c n)) := by
  obtain ⟨B, hB⟩ := h (n + 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun κ => B * κ⁻¹) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul B)
  filter_upwards [eventually_ge_atTop 1] with κ hκ
  have hκ0 : 0 < κ := by linarith
  have h1 := hB κ hκ
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
    rw [h0 m (Finset.mem_range.1 hm), zero_mul], zero_add] at h1
  have h2 : (κ : ℂ) ^ (e + n) * f κ - c n =
      (κ : ℂ) ^ (e + n) * (f κ - c n * (κ⁻¹ : ℝ) ^ (e + n)) := by
    rw [mul_sub, mul_left_comm, ← mul_pow, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ0.ne']
    simp
  rw [h2, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  have h3 : κ ^ (e + n) * κ⁻¹ ^ (e + n) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hκ0.ne', one_pow]
  rw [← add_assoc, pow_succ]
  linear_combination B * κ⁻¹ * h3

/-- The size of a Laplace integral of a function that is at most `B |y|^{m-1}`. -/
lemma exists_laplaceIntegral_le (m : ℕ) : ∃ c, 0 ≤ c ∧ ∀ (f : R3 → ℂ) (B : ℝ),
    (∀ y, ‖f y‖ ≤ B * (‖y‖ ^ m * ‖y‖⁻¹)) → ∀ κ, 0 < κ →
      ‖laplaceIntegral f κ‖ ≤ B * c * κ⁻¹ ^ (m + 2) ∧ (Measurable f →
        Integrable fun y => Real.exp (-(κ * ‖y‖)) • f y) := by
  have hs : (-3 : ℝ) < m - 1 := by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
  refine ⟨3 * volume.real (ball (0 : R3) 1) * Real.Gamma ((m : ℝ) - 1 + 3),
    mul_nonneg (by positivity) (Real.Gamma_nonneg_of_nonneg (by linarith)), fun f B hf κ hκ => ?_⟩
  obtain ⟨h1, h2⟩ := integral_rpow_norm_mul_exp hs hκ
  have h3 : ∀ᵐ y : R3, ‖Real.exp (-(κ * ‖y‖)) • f y‖ ≤
      B * (‖y‖ ^ ((m : ℝ) - 1) * Real.exp (-(κ * ‖y‖))) := by
    filter_upwards [ae_norm_pos] with y hy
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_sub hy, Real.rpow_natCast,
      Real.rpow_one, div_eq_mul_inv]
    calc _ ≤ Real.exp (-(κ * ‖y‖)) * (B * (‖y‖ ^ m * ‖y‖⁻¹)) := by gcongr; exact hf y
      _ = _ := by ring
  refine ⟨(norm_integral_le_of_norm_le (h1.const_mul B) h3).trans (le_of_eq ?_), fun hm =>
    (h1.const_mul B).mono' ((by fun_prop : Measurable fun y : R3 =>
      Real.exp (-(κ * ‖y‖))).smul hm).aestronglyMeasurable h3⟩
  rw [integral_const_mul, h2, show -((m : ℝ) - 1 + 3) = -((m + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hκ.le, Real.rpow_natCast, inv_pow]
  ring

/-- The Laplace integral of a homogeneous function. -/
lemma laplaceIntegral_homogeneous {f : R3 → ℂ} {m : ℕ}
    (hf : ∀ s > 0, ∀ y, f (s • y) = (s ^ m * s⁻¹ : ℝ) * f y) {κ : ℝ} (hκ : 0 < κ) :
    laplaceIntegral f κ = laplaceIntegral f 1 * (κ⁻¹ : ℝ) ^ (m + 2) := by
  have h1 := Measure.integral_comp_smul volume (fun y => Real.exp (-(κ * ‖y‖)) • f y) κ⁻¹
  have h2 : ∀ y : R3, Real.exp (-(κ * ‖κ⁻¹ • y‖)) • f (κ⁻¹ • y) =
      ((κ⁻¹ ^ m * κ : ℝ) : ℂ) * (Real.exp (-(1 * ‖y‖)) • f y) := fun y => by
    rw [hf _ (by positivity), norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_inv_cancel₀ hκ.ne', inv_inv, Complex.real_smul, Complex.real_smul]
    ring
  simp only [h2, integral_const_mul] at h1
  have h3 : (Module.finrank ℝ R3) = 3 := by simp
  rw [h3, inv_pow κ 3, inv_inv, abs_of_pos (by positivity), Complex.real_smul] at h1
  have h4 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  change ((κ⁻¹ ^ m * κ : ℝ) : ℂ) * laplaceIntegral f 1 =
    ((κ ^ 3 : ℝ) : ℂ) * laplaceIntegral f κ at h1
  push_cast at h1 ⊢
  have h5 : laplaceIntegral f κ = (κ : ℂ)⁻¹ ^ 3 * ((κ : ℂ) ^ 3 * laplaceIntegral f κ) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h4, one_pow, one_mul]
  rw [h5, ← h1]
  linear_combination ((κ : ℂ)⁻¹ ^ (m + 2) * laplaceIntegral f 1) * inv_mul_cancel₀ h4

/-- The integral of `e^{-|y|} |y|^{q-1} ξ^i η^j t^k g`. -/
def homogeneousMoment (𝓕 : Frame) (g : R3 → ℂ) (i j k q : ℕ) : ℂ :=
  laplaceIntegral (fun y => ((‖y‖ ^ q * ‖y‖⁻¹ : ℝ) : ℂ) * 𝓕.mono i j k y * g y) 1

lemma mono_smul (i j k : ℕ) (s : ℝ) (y : R3) :
    𝓕.mono i j k (s • y) = (s ^ (i + j + k) : ℝ) * 𝓕.mono i j k y := by
  have h : ∀ v : Fin 3 → ℂ, linearForm v (s • y) = s * linearForm v y := fun v => by
    simp only [linearForm, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Frame.mono, Frame.ξ, Frame.η, Frame.t, h]
  push_cast
  ring

lemma exists_le_of_homogeneous {g : R3 → ℂ} {n : ℕ} (hg : Continuous g)
    (hs : ∀ (s : ℝ) y, 0 ≤ s → g (s • y) = s ^ n * g y) :
    ∃ B, 0 ≤ B ∧ ∀ y, ‖g y‖ ≤ B * ‖y‖ ^ n := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨B, (norm_nonneg _).trans (hB 0 (by simp)), fun y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · have h1 := hs 0 0 le_rfl
    have h2 := hB 0 (by simp)
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using h2
    · rw [smul_zero, Complex.ofReal_zero, zero_pow hn.ne', zero_mul] at h1
      rw [h1]; simp [hn.ne']
  · have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    rw [h1, hs _ _ h0.le, ← h1, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']))
      (by positivity)

/-- The cutoff differs from one only by a function that vanishes to a high order. -/
lemma one_sub_cutoff_le (hr : 0 < r) (M : ℕ) (y : R3) :
    |1 - cutoff r (‖y‖ ^ 2)| ≤ (2 / r ^ 2) ^ M * ‖y‖ ^ (2 * M) := by
  rw [abs_of_nonneg (by linarith [cutoff_le_one r (‖y‖ ^ 2)]), pow_mul, ← mul_pow]
  rcases le_or_gt (‖y‖ ^ 2) (r ^ 2 / 2) with h | h
  · rw [cutoff_eq_one hr h, sub_self]; positivity
  · refine (sub_le_self 1 (cutoff_nonneg _ _)).trans (one_le_pow₀ ?_)
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    linarith

lemma laplaceIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℂ} {κ : ℝ}
    (h : ∀ i ∈ s, Integrable fun y => Real.exp (-(κ * ‖y‖)) • f i y) :
    laplaceIntegral (fun y => ∑ i ∈ s, f i y) κ = ∑ i ∈ s, laplaceIntegral (f i) κ := by
  simp only [laplaceIntegral, Finset.smul_sum]
  exact integral_finsetSum s h

/-- The expansion of the moments of a function with an expansion in homogeneous functions. -/
theorem exists_moment_series (hr : 0 < r) {u : R3 → ℂ} (hu : Continuous u) {g : ℕ → R3 → ℂ}
    (hg : ∀ n, Continuous (g n)) (hs : ∀ n (s : ℝ) y, 0 ≤ s → g n (s • y) = s ^ n * g n y)
    (M : ℕ) (h : ∃ C, ∀ y, ‖y‖ ≤ r → ‖u y - ∑ n ∈ Finset.range M, g n y‖ ≤ C * ‖y‖ ^ M)
    (i j k q : ℕ) : ∃ B, ∀ κ, 1 ≤ κ → ‖moment 𝓕 r u i j k q κ - ∑ n ∈ Finset.range M,
      homogeneousMoment 𝓕 (g n) i j k q * (κ⁻¹ : ℝ) ^ (i + j + k + q + 2 + n)‖ ≤
        B * κ⁻¹ ^ (i + j + k + q + 2 + M) := by
  obtain ⟨C, hC⟩ := h
  choose B hB0 hB using fun n => exists_le_of_homogeneous (hg n) (hs n)
  set m := i + j + k + q
  set H : ℕ → R3 → ℂ := fun n y => ((‖y‖ ^ q * ‖y‖⁻¹ : ℝ) : ℂ) * 𝓕.mono i j k y * g n y
  set E : ℕ → R3 → ℂ := fun n y => ((1 - cutoff r (‖y‖ ^ 2) : ℝ) : ℂ) * H n y
  set R : R3 → ℂ := fun y => momentKernel 𝓕 r i j k q y *
    (u y - ∑ n ∈ Finset.range M, g n y)
  have hχ : Measurable fun y : R3 => ((cutoff r (‖y‖ ^ 2) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp ((contDiff_cutoff r).continuous.comp
      (continuous_norm.pow 2))).measurable
  have hHm : ∀ n, Measurable (H n) := fun n =>
    ((by fun_prop : Measurable fun y : R3 => ((‖y‖ ^ q * ‖y‖⁻¹ : ℝ) : ℂ)).mul
      (measurable_mono i j k)).mul (hg n).measurable
  have hEm : ∀ n, Measurable (E n) := fun n => by
    simp only [E, Complex.ofReal_sub, Complex.ofReal_one]
    exact (measurable_const.sub hχ).mul (hHm n)
  have hRm : Measurable R := by
    refine Measurable.mul ?_ (hu.sub (continuous_finsetSum _ fun n _ => hg n)).measurable
    change Measurable fun y : R3 => ((‖y‖ ^ q * ‖y‖⁻¹ * cutoff r (‖y‖ ^ 2) : ℝ) : ℂ) *
      𝓕.mono i j k y
    simp only [Complex.ofReal_mul]
    exact ((by fun_prop : Measurable fun y : R3 => ((‖y‖ ^ q : ℝ) : ℂ) * ((‖y‖⁻¹ : ℝ) : ℂ)).mul
      hχ).mul (measurable_mono i j k)
  have hHb : ∀ n y, ‖H n y‖ ≤ B n * (‖y‖ ^ (m + n) * ‖y‖⁻¹) := fun n y => by
    simp only [H]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ‖y‖ ^ q * ‖y‖⁻¹ * ‖y‖ ^ (i + j + k) * (B n * ‖y‖ ^ n) := by
          gcongr
          exacts [𝓕.norm_mono_le i j k y, hB n y]
      _ = _ := by simp only [m]; ring
  have hEb : ∀ n y, ‖E n y‖ ≤ (2 / r ^ 2) ^ M * B n * (‖y‖ ^ (2 * M + (m + n)) * ‖y‖⁻¹) :=
    fun n y => by
      simp only [E]
      rw [norm_mul, Complex.norm_real]
      calc _ ≤ (2 / r ^ 2) ^ M * ‖y‖ ^ (2 * M) * (B n * (‖y‖ ^ (m + n) * ‖y‖⁻¹)) :=
            mul_le_mul (one_sub_cutoff_le hr M y) (hHb n y) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hRb : ∀ y, ‖R y‖ ≤ max C 0 * (‖y‖ ^ (m + M) * ‖y‖⁻¹) := fun y => by
    simp only [R, momentKernel]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (cutoff_nonneg _ _))]
    rcases le_or_gt ‖y‖ r with h1 | h1
    · calc _ ≤ ‖y‖ ^ q * ‖y‖⁻¹ * 1 * ‖y‖ ^ (i + j + k) * (max C 0 * ‖y‖ ^ M) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (cutoff_le_one _ _)
              (by positivity)) (𝓕.norm_mono_le i j k y) (norm_nonneg _) (by positivity))
              ((hC y h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = _ := by simp only [m]; ring
    · rw [cutoff_eq_zero hr (pow_le_pow_left₀ hr.le h1.le 2)]
      simp only [mul_zero, zero_mul]
      positivity
  obtain ⟨cR, hcR, hLR⟩ := exists_laplaceIntegral_le (m + M)
  choose cE hcE hLE using fun n => exists_laplaceIntegral_le (2 * M + (m + n))
  choose cH hcH hLH using fun n => exists_laplaceIntegral_le (m + n)
  refine ⟨max C 0 * cR + ∑ n ∈ Finset.range M, (2 / r ^ 2) ^ M * B n * cE n, fun κ hκ => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hH : ∀ n, homogeneousMoment 𝓕 (g n) i j k q * (κ⁻¹ : ℝ) ^ (m + 2 + n) =
      laplaceIntegral (H n) κ := fun n => by
    rw [laplaceIntegral_homogeneous (f := H n) (m := m + n) (fun s hs' y => ?_) hκ0,
      homogeneousMoment, add_right_comm]
    simp only [H]
    rw [mono_smul, hs n s y hs'.le, norm_smul, Real.norm_of_nonneg hs'.le, mul_inv]
    simp only [m]
    push_cast
    ring
  have hsplit : moment 𝓕 r u i j k q κ = laplaceIntegral R κ +
      ∑ n ∈ Finset.range M, laplaceIntegral (H n) κ -
        ∑ n ∈ Finset.range M, laplaceIntegral (E n) κ := by
    have h1 := fun n (_ : n ∈ Finset.range M) => (hLH n _ _ (hHb n) κ hκ0).2 (hHm n)
    have h2 := fun n (_ : n ∈ Finset.range M) => (hLE n _ _ (hEb n) κ hκ0).2 (hEm n)
    have h3 := (hLR _ _ hRb κ hκ0).2 hRm
    rw [← laplaceIntegral_sum _ h1, ← laplaceIntegral_sum _ h2]
    have h4 : ∀ {f : ℕ → R3 → ℂ}, (∀ n ∈ Finset.range M,
        Integrable fun y => Real.exp (-(κ * ‖y‖)) • f n y) →
        Integrable fun y => Real.exp (-(κ * ‖y‖)) • ∑ n ∈ Finset.range M, f n y := fun h => by
      simp only [Finset.smul_sum]
      exact integrable_finsetSum _ h
    simp only [moment, laplaceIntegral]
    have h5 : Integrable fun y => Real.exp (-(κ * ‖y‖)) • R y +
        Real.exp (-(κ * ‖y‖)) • ∑ n ∈ Finset.range M, H n y := h3.add (h4 h1)
    rw [← integral_add h3 (h4 h1), ← integral_sub h5 (h4 h2)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← smul_add, ← smul_sub]
    refine congrArg _ ?_
    simp only [R, E, H, momentKernel, ← Finset.mul_sum]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun n _ => hH n, hsplit]
  rw [show ∀ a b c : ℂ, a + b - c - b = a - c from fun a b c => by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ((hLR _ _ hRb κ hκ0).1.trans (le_of_eq (by ring))) ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (hLE n _ _ (hEb n) κ hκ0).1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by positivity) (hB0 n)) (hcE n))
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hκ) (by omega)

end MolecularGround
