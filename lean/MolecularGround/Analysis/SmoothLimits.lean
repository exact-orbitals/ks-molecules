module

public import MolecularGround.Analysis.WaveCovers
public import MolecularGround.Analysis.Orders

/-!
# Smooth limits

Let `R l` be functionals on test functions that are given by functions and converge to a functional
`A` with a rate `e^{-l/2}`. If the averages of `R l` over dilations have the decay `ρ^{-N} e^{B l}`
against waves along the dilations and the rotations, up to an error `e^{-l}`, with one `B` for all
`N`, then `A` is given by a smooth function (`exists_smooth_of_waveDecay`): against waves of the
length `ρ` one takes `l` proportional to `log ρ`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Real ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 K : Set (EuclideanSpace ℝ ι)}

/-- The derivatives of the product with a wave. -/
lemma DerivBound.mulWave (κ : EuclideanSpace ℝ ι) : ∀ (k : ℕ) (θ : ℝ) (a : OpenTest 𝒞) (M : ℝ),
    DerivBound k M a → DerivBound k ((1 + ‖κ‖) ^ k * M) (a.mulWave κ θ)
  | 0, θ, a, M, h => fun x => by
    rw [pow_zero, one_mul, OpenTest.mulWave_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le _ _ _)).trans (h x)
  | k + 1, θ, a, M, h => by
    have hM := h.nonneg
    have h1 : (1 + ‖κ‖) ^ k ≤ (1 + ‖κ‖) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg κ]) (Nat.le_succ k)
    refine ⟨(DerivBound.mulWave κ k θ a M h.of_succ).mono (mul_le_mul_of_nonneg_right h1 hM),
      fun i => ?_⟩
    · have h2 : partialDeriv i (a.mulWave κ θ) = fun x =>
          (OpenTest.deriv 𝒞 i a).mulWave κ θ x + κ i • a.mulWave κ (θ + π / 2) x := by
        funext x
        have h3 := ((((contDiff_wave κ θ).differentiable (by simp) x).hasFDerivAt.mul
          (a.smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
        have h4 := congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ))) h3
        have h5 := partialDeriv_wave κ θ i x
        rw [partialDeriv] at h5
        refine h4.trans ?_
        simp only [add_apply, smul_apply, h5, smul_eq_mul,
          OpenTest.mulWave_apply, OpenTest.deriv_apply, partialDeriv]
        ring
      rw [h2]
      have h3 := DerivBound.mulWave κ k θ (OpenTest.deriv 𝒞 i a) M (h.2 i)
      have h4 := (DerivBound.mulWave κ k (θ + π / 2) a M h.of_succ).const_smul (κ i)
        (OpenTest.smooth _)
      refine (h3.add (OpenTest.smooth _) ((OpenTest.smooth _).const_smul _) h4).mono ?_
      have h5 : |κ i| ≤ ‖κ‖ := PiLp.norm_apply_le κ i
      have h6 : 0 ≤ (1 + ‖κ‖) ^ k * M := by positivity
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h5 h6]

/-- A smooth weight on `[0, 1]` with the integral one. -/
lemma exists_unit_weight : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Set.Ioo 0 1 ∧
    ∫ s in (0 : ℝ)..1, φ s = 1 := by
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have h1 : tsupport (χ.normed volume) ⊆ Set.Ioo 0 1 := by
    rw [χ.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  refine ⟨χ.normed volume, χ.contDiff_normed, h1, ?_⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    ((subset_tsupport _).trans (h1.trans Set.Ioo_subset_Ioc_self)), χ.integral_normed]

/-- **Smooth limits.** -/
theorem exists_smooth_of_waveDecay (h : IsOpenCone 𝒞) {R : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ}
    (hR : ∀ a, Continuous fun l => R l a) {A : OpenTest 𝒞 → ℂ}
    (hG : ∀ l ≥ 0, ∃ G : EuclideanSpace ℝ ι → ℂ, ∀ a : OpenTest 𝒞,
      Integrable (fun x => a x • G x) ∧ R l a = ∫ x, a x • G x)
    (hA : HasOrder .scalar 𝒞 (fun l a => R l a - A a) (-1))
    (hd : ∀ K, IsCompact K → K ⊆ 𝒞 → ∃ B ≥ 0, ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ),
      tsupport φ ⊆ Set.Ioo 0 1 → ∀ (N : ℕ) (v : Option {p : ι × ι // p.1 ≠ p.2}),
        HasWaveDecay h.isOpen (coneField v) K N
          (fun l : Set.Ici (0 : ℝ) => averageL R hR hφ.continuous l)
          fun l ρ => Real.exp (B * l) + ρ ^ N * Real.exp (-l)) :
    ∃ α : EuclideanSpace ℝ ι → ℂ, ContDiffOn ℝ ∞ α 𝒞 ∧ ∀ a : OpenTest 𝒞, A a = ∫ x, a x • α x := by
  -- The rate.
  have h1 : ∀ K, IsCompact K → K ⊆ 𝒞 → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a : OpenTest 𝒞) (M : ℝ),
      (∀ x ∉ K, a x = 0) → DerivBound k M a → ∀ l ≥ 0,
        ‖R l a - A a‖ ≤ C * M * Real.exp (-(l / 2)) := fun K hK hK𝒞 => by
    obtain ⟨k, w, C, -, hC, h2⟩ := hA K hK hK𝒞 (1 / 2) (by norm_num)
    refine ⟨k, C, hC, fun a M ha hM l hl => ?_⟩
    have h3 := h2 a M ha hM l hl
    have h4 : (-1 + 1 / 2 : ℝ) * l = -(l / 2) := by ring
    rw [h4] at h3
    have h5 : 0 ≤ C * M * Real.exp (-(l / 2)) := by have := hM.nonneg; positivity
    change ‖R l a - A a‖ₑ ≤ _ at h3
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff h5).1 h3
  choose! G hG using hG
  have hw0 : ∀ (χ : OpenTest 𝒞) κ θ, ∀ x ∉ tsupport χ, χ.mulWave κ θ x = 0 := fun χ κ θ x hx => by
    rw [OpenTest.mulWave_apply, χ.eq_zero x hx, mul_zero]
  have e1 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  refine exists_smooth_of_waves (G := fun n : ℕ => G n)
    (r := fun n : ℕ => Real.exp (-((n : ℝ) / 2)))
    h.isOpen (fun n a => (hG n n.cast_nonneg a).1) (fun a => ?_) e1 (fun χ => ?_) fun χ N => ?_
  · obtain ⟨k, C, hC, h2⟩ := h1 _ a.isCompact a.2.2
    obtain ⟨M, hM⟩ := OpenTest.exists_derivBound k a
    have h3 : Tendsto (fun n : ℕ => C * M * Real.exp (-((n : ℝ) / 2))) atTop (𝓝 0) := by
      simpa using e1.const_mul (C * M)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) h3)
    rw [← (hG n n.cast_nonneg a).2]
    exact h2 a M a.eq_zero hM n n.cast_nonneg
  · obtain ⟨k, C, hC, h2⟩ := h1 _ χ.isCompact χ.2.2
    obtain ⟨M, hM⟩ := OpenTest.exists_derivBound k χ
    refine ⟨k, C * M, fun n κ θ => ?_⟩
    rw [← (hG n n.cast_nonneg _).2]
    refine (h2 _ _ (hw0 χ κ θ) (hM.mulWave κ k θ χ M) n n.cast_nonneg).trans (le_of_eq (by ring))
  -- The decay of the limit.
  obtain ⟨k₀, C₀, hC₀, h2⟩ := h1 _ χ.isCompact χ.2.2
  obtain ⟨M₀, hM₀⟩ := OpenTest.exists_derivBound k₀ χ
  have hM₀0 := hM₀.nonneg
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := exists_unit_weight
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hφ.continuous.continuousOn
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 (by simp))
  obtain ⟨B, hB, h3⟩ := hd _ χ.isCompact χ.2.2
  set L : ℝ := 2 * (k₀ + N) with hL
  set N' := N + ⌈B * L⌉₊ with hN'
  obtain ⟨k, C, hC, h4⟩ := exists_wave_le_of_fields h.isOpen (fun h0 => h.ne_zero 0 h0 rfl)
    χ.isCompact χ.2.2 (coneField (ι := ι)) (fun v => if v = none then 1 else 1 / 2)
      sum_coneField_sq N' (R := fun l : Set.Ici (0 : ℝ) => averageL R hR hφ.continuous l)
        (E := fun l ρ => Real.exp (B * l) + ρ ^ N' * Real.exp (-l)) fun v => by
          obtain ⟨k, C, hC, h5⟩ := h3 φ hφ hφ1 N' v
          exact ⟨k, C, hC, fun l η hη => h5 l η hη.le⟩
  obtain ⟨M, hM⟩ := OpenTest.exists_derivBound k χ
  have hM0 := hM.nonneg
  set C₁ := ∫ x, ‖χ x • G 0 x‖ with hC₁
  have hC₁0 : 0 ≤ C₁ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C₀ * (2 ^ k₀ * M₀) + C₁ + (W * (C₀ * (2 ^ k₀ * M₀)) + 2 * (C * M)), fun κ θ => ?_⟩
  have hs : 0 ≤ C₀ * (2 ^ k₀ * M₀) := by positivity
  rcases le_or_gt 1 ‖κ‖ with hκ | hκ
  · -- High frequencies.
    set ρ := ‖κ‖ with hρ
    have hρ0 : 0 < ρ := one_pos.trans_le hκ
    set l := L * Real.log ρ with hl
    have hl0 : 0 ≤ l := mul_nonneg (by positivity) (Real.log_nonneg hκ)
    have h5 := h4 ⟨l, hl0⟩ (ρ⁻¹ • κ) (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, ← hρ, inv_mul_cancel₀ hρ0.ne'])
      ρ hρ0.le θ χ M χ.eq_zero hM
    rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul] at h5
    set a := χ.mulWave κ θ with ha
    -- The average is close to the limit.
    have h6 : ‖averageL R hR hφ.continuous l a - A a‖ ≤
        W * (C₀ * ((1 + ρ) ^ k₀ * M₀) * Real.exp (-(l / 2))) := by
      have i1 : IntervalIntegrable (fun s => φ s • R (l + s) a) volume 0 1 :=
        (hφ.continuous.smul ((hR a).comp (continuous_const.add continuous_id))).intervalIntegrable
          _ _
      have i2 : IntervalIntegrable (fun s => φ s • A a) volume 0 1 :=
        (hφ.continuous.smul continuous_const).intervalIntegrable _ _
      have g1 : A a = ∫ s in (0 : ℝ)..1, φ s • A a := by
        rw [intervalIntegral.integral_smul_const, hφ2, one_smul]
      have g2 : averageL R hR hφ.continuous l a - A a =
          ∫ s in (0 : ℝ)..1, φ s • (R (l + s) a - A a) := by
        conv_lhs => rw [g1]
        rw [averageL_apply, ← intervalIntegral.integral_sub i1 i2]
        simp only [smul_sub]
      rw [g2]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun s => φ s • (R (l + s) a - A a))
        (C := W * (C₀ * ((1 + ρ) ^ k₀ * M₀) * Real.exp (-(l / 2)))) fun s hs => ?_).trans
          (le_of_eq (by rw [sub_zero, abs_one, mul_one]))
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [norm_smul]
      refine mul_le_mul (hW s ⟨hs.1.le, hs.2⟩) ?_ (norm_nonneg _) hW0
      refine (h2 a _ (hw0 χ κ θ) (hM₀.mulWave κ k₀ θ χ M₀) (l + s)
        (add_nonneg hl0 hs.1.le)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.exp_le_exp.2 (by linarith [hs.1])
    have h7 : Real.exp (-(l / 2)) = (ρ ^ (k₀ + N))⁻¹ := by
      rw [← Real.exp_log (pow_pos hρ0 (k₀ + N)), ← Real.exp_neg, Real.log_pow]
      congr 1
      rw [hl, hL]
      push_cast
      ring
    have h8 : ρ ^ N * ‖averageL R hR hφ.continuous l a‖ ≤ 2 * (C * M) := by
      set J := ⌈B * L⌉₊ with hJ
      have hlog := Real.log_nonneg hκ
      have g1 : Real.exp (B * l) ≤ ρ ^ J := by
        rw [← Real.exp_log (pow_pos hρ0 J), Real.log_pow, hl, ← mul_assoc]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog)
      have g2 : ρ ^ N * Real.exp (-l) ≤ 1 := by
        rw [← Real.exp_log (pow_pos hρ0 N), Real.log_pow, ← Real.exp_add, Real.exp_le_one_iff, hl,
          hL]
        have : (0 : ℝ) ≤ (2 * k₀ + N) * Real.log ρ := by positivity
        linarith
      have g3 : ρ ^ J * (ρ ^ N * ‖averageL R hR hφ.continuous l a‖) ≤
          ρ ^ J * (2 * (C * M)) := by
        rw [← mul_assoc, ← pow_add, add_comm J N]
        refine h5.trans ?_
        have g4 : ρ ^ N' * Real.exp (-l) ≤ ρ ^ J := by
          rw [hN', pow_add, mul_right_comm]
          exact mul_le_of_le_one_left (by positivity) g2
        have g5 : 0 ≤ C * M := by positivity
        refine (mul_le_mul_of_nonneg_left (add_le_add g1 g4) g5).trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left g3 (pow_pos hρ0 J)
    have h9 : ρ ^ N * ‖averageL R hR hφ.continuous l a - A a‖ ≤ W * (C₀ * (2 ^ k₀ * M₀)) := by
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_
      have g1 : (1 + ρ) ^ k₀ ≤ 2 ^ k₀ * ρ ^ k₀ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) k₀
      have g2 : ρ ^ N * (W * (C₀ * ((1 + ρ) ^ k₀ * M₀) * Real.exp (-(l / 2)))) =
          (1 + ρ) ^ k₀ * (W * (C₀ * M₀) * (ρ ^ k₀)⁻¹) := by
        rw [h7, pow_add]
        field_simp
      rw [g2]
      refine (mul_le_mul_of_nonneg_right g1 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h10 : ‖A a‖ ≤ ‖averageL R hR hφ.continuous l a - A a‖ +
        ‖averageL R hR hφ.continuous l a‖ := by
      rw [norm_sub_rev]
      simpa using norm_add_le (A a - averageL R hR hφ.continuous l a)
        (averageL R hR hφ.continuous l a)
    refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans ?_
    rw [mul_add]
    linarith
  · -- Low frequencies.
    set a := χ.mulWave κ θ with ha
    have h5 := h2 a _ (hw0 χ κ θ) (hM₀.mulWave κ k₀ θ χ M₀) 0 le_rfl
    have h6 : ‖R 0 a‖ ≤ C₁ := by
      rw [(hG 0 le_rfl a).2]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (hG 0 le_rfl a).1.norm
        (hG 0 le_rfl χ).1.norm fun x => ?_)
      rw [norm_smul, norm_smul, ha, OpenTest.mulWave_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le _ _ _))
        (norm_nonneg _)
    have h7 : (1 + ‖κ‖) ^ k₀ ≤ 2 ^ k₀ := pow_le_pow_left₀ (by positivity) (by linarith) k₀
    have h8 : ‖A a‖ ≤ ‖R 0 a - A a‖ + ‖R 0 a‖ := by
      rw [norm_sub_rev]
      simpa using norm_add_le (A a - R 0 a) (R 0 a)
    have h9 : ‖κ‖ ^ N * ‖A a‖ ≤ ‖A a‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hκ.le)
    rw [zero_div, neg_zero, Real.exp_zero, mul_one] at h5
    have h10 : C₀ * ((1 + ‖κ‖) ^ k₀ * M₀) ≤ C₀ * (2 ^ k₀ * M₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 hM₀0) hC₀
    have h11 : 0 ≤ W * (C₀ * (2 ^ k₀ * M₀)) + 2 * (C * M) := by positivity
    linarith

end MolecularGround
