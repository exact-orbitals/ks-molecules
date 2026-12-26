module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# An equation with a singular point

The equation `½ (κ² - κ_c²) y' + (γ κ - Z) y = S` on `[κ_c, ∞)`. It holds for the moments of a
solution of the Schrödinger equation against `e^{-κ|y|}`. The solution that is regular at `κ_c` is
as small as `S / κ`, unless `S` decays faster than the homogeneous solution `κ^{-2γ}`. In that case
`κ^{2γ} y` has a limit, and `y` is small when the limit is zero.
-/

open Filter Topology Set

@[expose] public noncomputable section

namespace MolecularGround

/-- `y` solves `½ (κ² - κ_c²) y' + (γ κ - Z) y = S` for `κ ≥ κ_c`. -/
structure MomentEquation (γ Z κc : ℝ) (y S : ℝ → ℂ) : Prop where
  differentiable : ∀ κ, κc ≤ κ → DifferentiableAt ℝ y κ
  eq : ∀ κ, κc ≤ κ → ((κ ^ 2 - κc ^ 2) / 2) • deriv y κ + (γ * κ - Z) • y κ = S κ

variable {γ Z e : ℝ}

/-- A source that decays more slowly than `κ^{1-2γ}` gives a solution of the size `S / κ`. -/
theorem exists_moment_bound (hγ : 0 < γ) (heγ : e < 2 * γ) :
    ∃ κ₀ C : ℝ, 1 ≤ κ₀ ∧ 0 < C ∧ ∀ κc, κ₀ ≤ κc → ∀ (σ : ℝ) (y S : ℝ → ℂ),
      MomentEquation γ Z κc y S → (∀ κ, κc ≤ κ → ‖S κ‖ ≤ σ * κ ^ (1 - e)) →
      ∀ κ, κc ≤ κ → ‖y κ‖ ≤ C * σ * κ ^ (-e) := by
  set ε := min γ (γ - e / 2) / 2 with hε
  have hε0 : 0 < ε := half_pos (lt_min hγ (by linarith))
  refine ⟨max 1 (Z / ε), 1 / ε, le_max_left _ _, by positivity, ?_⟩
  intro κc hκc σ y S hy hS κ₁ hκ₁
  have hκc1 : 1 ≤ κc := (le_max_left _ _).trans hκc
  have hκcZ : Z ≤ ε * κc := by
    have := (le_max_right _ _).trans hκc
    rw [div_le_iff₀ hε0] at this
    linarith
  let f : ℝ → ℝ := fun κ => ‖y κ‖ ^ 2 * κ ^ (2 * e)
  have hfc : ContinuousOn f (Icc κc κ₁) := fun κ hκ =>
    (((hy.differentiable κ hκ.1).continuousAt.norm.pow 2).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hκ.1])))).continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hκ₁) hfc
  have hs0 : 0 < s := by linarith [hs.1]
  have hkey : ‖y s‖ ≤ 1 / ε * σ * s ^ (-e) := by
    have hd : HasDerivAt f (2 * inner ℝ (y s) (deriv y s) * s ^ (2 * e) +
        ‖y s‖ ^ 2 * (2 * e * s ^ (2 * e - 1))) s := by
      have h1 := (hy.differentiable s hs.1).hasDerivAt.norm_sq
      have h2 := Real.hasDerivAt_rpow_const (x := s) (p := 2 * e) (Or.inl hs0.ne')
      exact h1.mul h2
    have hcone : κc - s ∈ posTangentConeAt (Icc κc κ₁) s :=
      sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc κc κ₁).segment_subset hs (left_mem_Icc.2 hκ₁))
    have h3 := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hcone
    have h4 : 0 ≤ (s - κc) * (inner ℝ (y s) (deriv y s) * s + e * ‖y s‖ ^ 2) := by
      have h5 : s ^ (2 * e - 1) * s = s ^ (2 * e) := by
        rw [← Real.rpow_add_one hs0.ne']; ring_nf
      have h6 : 0 < s ^ (2 * e - 1) := Real.rpow_pos_of_pos hs0 _
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ← h5] at h3
      nlinarith
    have h7 := congrArg (fun z => inner ℝ (y s) z) (hy.eq s hs.1)
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h7
    have h8 : inner ℝ (y s) (S s) ≤ ‖y s‖ * (σ * s ^ (1 - e)) :=
      (real_inner_le_norm _ _).trans (by gcongr; exact hS s hs.1)
    have h9 : ε * s * ‖y s‖ ^ 2 ≤ inner ℝ (y s) (S s) := by
      have h10 : 0 ≤ (s ^ 2 - κc ^ 2) / 2 * inner ℝ (y s) (deriv y s) +
          (s ^ 2 - κc ^ 2) / (2 * s) * e * ‖y s‖ ^ 2 := by
        have h11 : 0 ≤ (s + κc) / (2 * s) *
            ((s - κc) * (inner ℝ (y s) (deriv y s) * s + e * ‖y s‖ ^ 2)) :=
          mul_nonneg (by positivity) h4
        have h12 : (s + κc) / (2 * s) *
            ((s - κc) * (inner ℝ (y s) (deriv y s) * s + e * ‖y s‖ ^ 2)) =
            (s ^ 2 - κc ^ 2) / 2 * inner ℝ (y s) (deriv y s) +
              (s ^ 2 - κc ^ 2) / (2 * s) * e * ‖y s‖ ^ 2 := by
          field_simp
          ring
        linarith
      have h11 : 2 * ε * s ≤ γ * s - (s ^ 2 - κc ^ 2) / (2 * s) * e := by
        have h12 : 2 * ε = min γ (γ - e / 2) := by rw [hε]; ring
        have h13 : 0 ≤ (s ^ 2 - κc ^ 2) / (2 * s) :=
          div_nonneg (by nlinarith [hs.1]) (by linarith)
        have h14 : (s ^ 2 - κc ^ 2) / (2 * s) ≤ s / 2 := by
          rw [div_le_div_iff₀ (by linarith) zero_lt_two]
          nlinarith [sq_nonneg κc]
        rw [h12]
        rcases le_total e 0 with he | he
        · have := mul_le_mul_of_nonneg_right (min_le_left γ (γ - e / 2)) hs0.le
          nlinarith [mul_nonneg h13 (neg_nonneg.2 he)]
        · have := mul_le_mul_of_nonneg_right (min_le_right γ (γ - e / 2)) hs0.le
          nlinarith [mul_le_mul_of_nonneg_right h14 he]
      have h12 := mul_le_mul_of_nonneg_right h11 (sq_nonneg ‖y s‖)
      have h13 : Z * ‖y s‖ ^ 2 ≤ ε * s * ‖y s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hκcZ.trans (mul_le_mul_of_nonneg_left hs.1 hε0.le))
          (sq_nonneg _)
      rw [← h7]
      linarith
    have h16 : s ^ (1 - e) = s * s ^ (-e) := by
      rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_one]
    rcases (norm_nonneg (y s)).eq_or_lt with h0 | h0
    · rw [← h0]
      have := (norm_nonneg _).trans (hS s hs.1)
      rw [h16] at this
      have h17 : 0 ≤ σ * s ^ (-e) := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * _) hs0
      rw [mul_assoc]
      positivity
    · have h18 := h9.trans h8
      rw [h16] at h18
      have h19 : ε * ‖y s‖ ≤ σ * s ^ (-e) := by
        refine le_of_mul_le_mul_left ?_ (mul_pos hs0 h0)
        linarith
      rw [mul_assoc, one_div, ← div_eq_inv_mul, le_div_iff₀ hε0]
      linarith
  have hκ₁0 : 0 < κ₁ := by linarith
  have hpow : ∀ κ : ℝ, 0 < κ → f κ = (‖y κ‖ * κ ^ e) ^ 2 := fun κ hκ => by
    rw [mul_pow, ← Real.rpow_natCast (κ ^ e), ← Real.rpow_mul hκ.le]
    simp only [f, mul_comm (2 : ℝ) e, Nat.cast_ofNat]
  have h1 : f κ₁ ≤ f s := hmax (right_mem_Icc.2 hκ₁)
  rw [hpow _ hκ₁0, hpow _ hs0] at h1
  have h2 := (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have h3 : ‖y s‖ * s ^ e ≤ 1 / ε * σ := by
    have := mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hs0.le e)
    rwa [mul_assoc (1 / ε * σ), ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, mul_one]
      at this
  rw [Real.rpow_neg hκ₁0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hκ₁0 _)]
  exact h2.trans h3

/-- A function whose derivative is at most `-B'`, where `B` tends to zero, has a limit. -/
lemma exists_tendsto_of_deriv_le {a : ℝ → ℂ} {B B' : ℝ → ℝ} {k : ℝ}
    (ha : ∀ κ, k ≤ κ → DifferentiableAt ℝ a κ) (hB : ∀ κ, k ≤ κ → HasDerivAt B (-B' κ) κ)
    (h : ∀ κ, k ≤ κ → ‖deriv a κ‖ ≤ B' κ) (hB0 : Tendsto B atTop (𝓝 0)) :
    ∃ T, Tendsto a atTop (𝓝 T) ∧ ∀ κ, k ≤ κ → ‖T - a κ‖ ≤ B κ := by
  have hstep : ∀ κ κ', k ≤ κ → κ ≤ κ' → ‖a κ' - a κ‖ ≤ B κ - B κ' := by
    intro κ κ' hκ hκ'
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t => a t - a κ)
      (f' := deriv a) (a := κ) (b := κ') (B := fun t => B κ - B t) (B' := B')
      (fun t ht => ((ha t (hκ.trans ht.1)).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun t ht => ((ha t (hκ.trans ht.1)).hasDerivAt.sub_const _).hasDerivWithinAt)
      (by simp)
      (fun t ht => (continuousAt_const.sub
        (hB t (hκ.trans ht.1)).continuousAt).continuousWithinAt)
      (fun t ht => by simpa using ((hB t (hκ.trans ht.1)).const_sub (B κ)).hasDerivWithinAt)
      (fun t ht => h t (hκ.trans ht.1))
    exact this (right_mem_Icc.2 hκ')
  have hB1 : ∀ κ, k ≤ κ → 0 ≤ B κ := fun κ hκ =>
    le_of_tendsto hB0 ((eventually_ge_atTop κ).mono fun κ' hκ' => by
      linarith [(norm_nonneg _).trans (hstep κ κ' hκ hκ')])
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ((hB0.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop k)).exists
    refine ⟨N, fun κ hκ => ?_⟩
    rw [dist_eq_norm]
    linarith [hstep N κ hN.2 hκ, hB1 κ (hN.2.trans hκ), hN.1]
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨T, hT, fun κ hκ => le_of_tendsto (hT.sub_const (a κ)).norm ?_⟩
  exact (eventually_ge_atTop κ).mono fun κ' hκ' => by
    linarith [hstep κ κ' hκ hκ', hB1 κ' (hκ.trans hκ')]

/-- The derivative of `κ^{2γ} y` for a solution `y`. -/
lemma MomentEquation.norm_deriv_le {κc : ℝ} {y S : ℝ → ℂ} (hγ : 0 ≤ γ)
    (hy : MomentEquation γ Z κc y S) (hκc : 1 ≤ κc) (hZ : |Z| ≤ κc) {κ : ℝ} (hκ : 2 * κc ≤ κ) :
    DifferentiableAt ℝ (fun κ => κ ^ (2 * γ) • y κ) κ ∧
    ‖deriv (fun κ => κ ^ (2 * γ) • y κ) κ‖ ≤ 3 * κ ^ (2 * γ - 2) * ‖S κ‖ +
      3 * (1 + γ) * κc / κ ^ 2 * ‖κ ^ (2 * γ) • y κ‖ := by
  have hκ0 : 0 < κ := by linarith
  have hd : 0 < κ ^ 2 - κc ^ 2 := by nlinarith
  have h1 : HasDerivAt (fun κ => κ ^ (2 * γ) • y κ) (κ ^ (2 * γ) • deriv y κ +
      (2 * γ * κ ^ (2 * γ - 1)) • y κ) κ :=
    (Real.hasDerivAt_rpow_const (p := 2 * γ) (Or.inl hκ0.ne')).smul
      (hy.differentiable κ (by linarith)).hasDerivAt
  refine ⟨h1.differentiableAt, ?_⟩
  have h2 : deriv y κ = (2 / (κ ^ 2 - κc ^ 2)) • (S κ - (γ * κ - Z) • y κ) := by
    rw [← hy.eq κ (by linarith), add_sub_cancel_right, smul_smul]
    rw [show 2 / (κ ^ 2 - κc ^ 2) * ((κ ^ 2 - κc ^ 2) / 2) = 1 by field_simp, one_smul]
  have h3 : κ ^ (2 * γ - 1) = κ ^ (2 * γ) / κ := by
    rw [Real.rpow_sub hκ0, Real.rpow_one]
  have h4 : κ ^ (2 * γ - 2) = κ ^ (2 * γ) / κ ^ 2 := by
    rw [Real.rpow_sub hκ0, Real.rpow_two]
  rw [h1.deriv, h2, h3, h4]
  have hP : 0 < κ ^ (2 * γ) := Real.rpow_pos_of_pos hκ0 _
  generalize κ ^ (2 * γ) = P at hP ⊢
  have h5 : P • (2 / (κ ^ 2 - κc ^ 2)) • (S κ - (γ * κ - Z) • y κ) + (2 * γ * (P / κ)) • y κ =
      (P * (2 / (κ ^ 2 - κc ^ 2))) • S κ +
        (2 * (Z * κ - γ * κc ^ 2) / (κ * (κ ^ 2 - κc ^ 2))) • P • y κ := by
    have h6 : ((κ : ℂ) ^ 2 - (κc : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd.ne'
    have h7 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  have h8 : 3 / 4 * κ ^ 2 ≤ κ ^ 2 - κc ^ 2 := by nlinarith
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hd (by positivity)]
    nlinarith
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hκ0 hd)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h9 : |2 * (Z * κ - γ * κc ^ 2)| ≤ 2 * ((1 + γ) * κc * κ) := by
      rw [abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) zero_le_two
      rw [abs_mul Z κ, abs_of_pos hκ0, abs_of_nonneg (show 0 ≤ γ * κc ^ 2 by positivity)]
      have h10 : 0 ≤ γ * κc * (κ - κc) :=
        mul_nonneg (mul_nonneg hγ (by linarith)) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hZ hκ0.le]
    rw [div_le_div_iff₀ (mul_pos hκ0 hd) (by positivity)]
    calc |2 * (Z * κ - γ * κc ^ 2)| * κ ^ 2 ≤ 2 * ((1 + γ) * κc * κ) * κ ^ 2 := by gcongr
      _ ≤ 3 * (1 + γ) * κc * (κ * (3 / 4 * κ ^ 2)) := by
        have : 0 ≤ (1 + γ) * κc * κ ^ 3 := by positivity
        nlinarith
      _ ≤ _ := by gcongr

/-- A source that decays faster than `κ^{1-2γ}` gives a solution for which `κ^{2γ} y` has a limit.
If the limit is zero, then the solution has the size `S / κ`. -/
theorem exists_moment_limit (hγ : 1 ≤ γ) (heγ : 2 * γ < e) :
    ∃ κ₀ C : ℝ, 1 ≤ κ₀ ∧ 0 < C ∧ ∀ κc, κ₀ ≤ κc → ∀ (σ : ℝ) (y S : ℝ → ℂ),
      MomentEquation γ Z κc y S → (∀ κ, κc ≤ κ → ‖S κ‖ ≤ σ * κ ^ (1 - e)) →
      ∃ T : ℂ, Tendsto (fun κ : ℝ => κ ^ (2 * γ) • y κ) atTop (𝓝 T) ∧
        ‖T‖ ≤ C * σ * κc ^ (2 * γ - e) ∧
        (T = 0 → ∀ κ, κc ≤ κ → ‖y κ‖ ≤ C * σ * κ ^ (-e)) := by
  obtain ⟨κ₀, C₁, hκ₀, hC₁, hfwd⟩ := exists_moment_bound (γ := γ) (Z := Z) (e := 2 * γ - 1 / 2)
    (by linarith) (by linarith)
  set D := 3 * (1 + γ) with hD
  have hD0 : 0 < D := by positivity
  have hδ : 0 < e - 2 * γ := by linarith
  set Λ := 2 * D with hΛ
  have hΛ2 : 2 ≤ Λ := by rw [hΛ, hD]; linarith
  refine ⟨max κ₀ |Z|, 2 * C₁ + 3 / (e - 2 * γ) + 2 * D * C₁ +
    (6 / (e - 2 * γ) + C₁ * Λ ^ (e - 2 * γ + 1 / 2)),
    hκ₀.trans (le_max_left _ _), by positivity, ?_⟩
  intro κc hκc σ y S hy hS
  have hκc0 := (le_max_left _ _).trans hκc
  have hκc1 : 1 ≤ κc := hκ₀.trans hκc0
  have hκcp : 0 < κc := by linarith
  have hκcZ : |Z| ≤ κc := (le_max_right _ _).trans hκc
  have hσ : 0 ≤ σ := by
    have := (norm_nonneg _).trans (hS κc le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hκcp _)
  -- the bound from `κc`
  have hA : ∀ κ, κc ≤ κ → ‖y κ‖ ≤ C₁ * (σ * κc ^ (2 * γ - 1 / 2 - e)) * κ ^ (-(2 * γ - 1 / 2)) := by
    refine hfwd κc hκc0 _ y S hy fun κ hκ => (hS κ hκ).trans ?_
    have hκp : 0 < κ := by linarith
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hσ
    rw [show 1 - e = (2 * γ - 1 / 2 - e) + (1 - (2 * γ - 1 / 2)) by ring, Real.rpow_add hκp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hκcp hκ (by linarith))
      (Real.rpow_nonneg hκp.le _)
  set q := σ * κc ^ (2 * γ - 1 / 2 - e) with hq
  have hq0 : 0 ≤ q := mul_nonneg hσ (Real.rpow_nonneg hκcp.le _)
  have hA' : ∀ κ, κc ≤ κ → ‖κ ^ (2 * γ) • y κ‖ ≤ C₁ * q * κ ^ (1 / 2 : ℝ) := by
    intro κ hκ
    have hκp : 0 < κ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hκp.le _)]
    calc κ ^ (2 * γ) * ‖y κ‖ ≤ κ ^ (2 * γ) * (C₁ * q * κ ^ (-(2 * γ - 1 / 2))) :=
          mul_le_mul_of_nonneg_left (hA κ hκ) (Real.rpow_nonneg hκp.le _)
      _ = C₁ * q * (κ ^ (2 * γ) * κ ^ (-(2 * γ - 1 / 2))) := by ring
      _ = C₁ * q * κ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hκp]; ring_nf
  -- the derivative
  have hder : ∀ κ, 2 * κc ≤ κ → DifferentiableAt ℝ (fun κ => κ ^ (2 * γ) • y κ) κ ∧
      ‖deriv (fun κ => κ ^ (2 * γ) • y κ) κ‖ ≤
        3 * σ * κ ^ (2 * γ - e - 1) + D * κc / κ ^ 2 * ‖κ ^ (2 * γ) • y κ‖ := by
    intro κ hκ
    have hκp : 0 < κ := by linarith
    obtain ⟨h1, h2⟩ := hy.norm_deriv_le (by linarith) hκc1 hκcZ hκ
    refine ⟨h1, h2.trans (add_le_add_left ?_ _)⟩
    calc 3 * κ ^ (2 * γ - 2) * ‖S κ‖ ≤ 3 * κ ^ (2 * γ - 2) * (σ * κ ^ (1 - e)) :=
          mul_le_mul_of_nonneg_left (hS κ (by linarith))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hκp.le _))
      _ = 3 * σ * (κ ^ (2 * γ - 2) * κ ^ (1 - e)) := by ring
      _ = 3 * σ * κ ^ (2 * γ - e - 1) := by rw [← Real.rpow_add hκp]; ring_nf
  have hpow : ∀ κ : ℝ, 0 < κ → HasDerivAt (fun κ : ℝ => 3 * σ / (e - 2 * γ) * κ ^ (2 * γ - e))
      (-(3 * σ * κ ^ (2 * γ - e - 1))) κ := by
    intro κ hκ
    have := (Real.hasDerivAt_rpow_const (p := 2 * γ - e) (Or.inl hκ.ne')).const_mul
      (3 * σ / (e - 2 * γ))
    convert this using 1
    field_simp
    ring
  have hpow0 : Tendsto (fun κ : ℝ => 3 * σ / (e - 2 * γ) * κ ^ (2 * γ - e)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hδ).const_mul (3 * σ / (e - 2 * γ))
    simpa [neg_sub] using this
  have hqκ : q * κc ^ (1 / 2 : ℝ) = σ * κc ^ (2 * γ - e) := by
    rw [hq, mul_assoc, ← Real.rpow_add hκcp]
    ring_nf
  obtain ⟨T, hT, hTB⟩ := exists_tendsto_of_deriv_le (k := 2 * κc)
    (a := fun κ => κ ^ (2 * γ) • y κ)
    (B := fun κ => 3 * σ / (e - 2 * γ) * κ ^ (2 * γ - e) +
      2 * D * κc * C₁ * q * κ ^ (-(1 / 2) : ℝ))
    (B' := fun κ => 3 * σ * κ ^ (2 * γ - e - 1) + D * κc * C₁ * q * κ ^ (-(1 / 2) - 1 : ℝ))
    (fun κ hκ => (hder κ hκ).1)
    (fun κ hκ => by
      have hκp : 0 < κ := by linarith
      have := (hpow κ hκp).add ((Real.hasDerivAt_rpow_const (p := (-(1 / 2) : ℝ))
        (Or.inl hκp.ne')).const_mul (2 * D * κc * C₁ * q))
      convert this using 1
      ring)
    (fun κ hκ => by
      have hκp : 0 < κ := by linarith
      refine (hder κ hκ).2.trans (add_le_add_right ?_ _)
      calc D * κc / κ ^ 2 * ‖κ ^ (2 * γ) • y κ‖
          ≤ D * κc / κ ^ 2 * (C₁ * q * κ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hA' κ (by linarith)) (by positivity)
        _ = D * κc * C₁ * q * (κ ^ (1 / 2 : ℝ) / κ ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; ring
        _ = D * κc * C₁ * q * κ ^ (-(1 / 2) - 1 : ℝ) := by
            rw [← Real.rpow_sub hκp]; norm_num)
    (by
      have := hpow0.add ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
        (2 * D * κc * C₁ * q))
      simpa using this)
  have h2κ : ∀ p : ℝ, p ≤ 0 → (2 * κc) ^ p ≤ κc ^ p := fun p hp =>
    Real.rpow_le_rpow_of_nonpos hκcp (by linarith) hp
  have hσκ : 0 ≤ σ * κc ^ (2 * γ - e) := mul_nonneg hσ (Real.rpow_nonneg hκcp.le _)
  refine ⟨T, hT, ?_, ?_⟩
  · have h1 := hTB (2 * κc) le_rfl
    have h2 := hA' (2 * κc) (by linarith)
    have h3 : (2 * κc) ^ (1 / 2 : ℝ) ≤ 2 * κc ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow zero_le_two hκcp.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hκcp.le _)
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h4 : κc * (2 * κc) ^ (-(1 / 2) : ℝ) ≤ κc ^ (1 / 2 : ℝ) := by
      calc κc * (2 * κc) ^ (-(1 / 2) : ℝ) ≤ κc ^ (1 : ℝ) * κc ^ (-(1 / 2) : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (h2κ _ (by norm_num)) hκcp.le
        _ = κc ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hκcp]; norm_num
    have h5 : ‖T‖ ≤ 3 * σ / (e - 2 * γ) * κc ^ (2 * γ - e) +
        2 * D * C₁ * (q * κc ^ (1 / 2 : ℝ)) + 2 * C₁ * (q * κc ^ (1 / 2 : ℝ)) := by
      have h6 : ‖T‖ ≤ ‖T - (2 * κc) ^ (2 * γ) • y (2 * κc)‖ +
          ‖(2 * κc) ^ (2 * γ) • y (2 * κc)‖ := by
        simpa using norm_add_le (T - (2 * κc) ^ (2 * γ) • y (2 * κc))
          ((2 * κc) ^ (2 * γ) • y (2 * κc))
      have h7 := mul_le_mul_of_nonneg_left (h2κ (2 * γ - e) (by linarith))
        (by positivity : 0 ≤ 3 * σ / (e - 2 * γ))
      have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * D * C₁ * q)
      have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C₁ * q)
      nlinarith
    rw [hqκ] at h5
    have h10 : 0 ≤ (6 / (e - 2 * γ) + C₁ * Λ ^ (e - 2 * γ + 1 / 2)) *
        (σ * κc ^ (2 * γ - e)) := by positivity
    calc ‖T‖ ≤ _ := h5
      _ = (2 * C₁ + 3 / (e - 2 * γ) + 2 * D * C₁) * (σ * κc ^ (2 * γ - e)) := by ring
      _ ≤ _ := by rw [mul_assoc]; linarith
  · intro hT0 κ hκ
    have hκp : 0 < κ := by linarith
    have hκe : 0 ≤ σ * κ ^ (-e) := mul_nonneg hσ (Real.rpow_nonneg hκp.le _)
    suffices h : ‖y κ‖ ≤ (6 / (e - 2 * γ) + C₁ * Λ ^ (e - 2 * γ + 1 / 2)) * (σ * κ ^ (-e)) by
      have : 0 ≤ (2 * C₁ + 3 / (e - 2 * γ) + 2 * D * C₁) * (σ * κ ^ (-e)) := by positivity
      rw [mul_assoc]
      linarith
    rcases le_total κ (Λ * κc) with hκΛ | hκΛ
    · have h1 : κc ^ (2 * γ - 1 / 2 - e) ≤ Λ ^ (e - 2 * γ + 1 / 2) * κ ^ (2 * γ - 1 / 2 - e) := by
        have h2 : (κ / Λ) ^ (2 * γ - 1 / 2 - e) =
            Λ ^ (e - 2 * γ + 1 / 2) * κ ^ (2 * γ - 1 / 2 - e) := by
          rw [Real.div_rpow hκp.le (by linarith), div_eq_mul_inv, ← Real.rpow_neg (by linarith),
            mul_comm]
          ring_nf
        rw [← h2]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          ((div_le_iff₀' (by linarith)).2 hκΛ) (by linarith)
      have h3 : 0 ≤ 6 / (e - 2 * γ) * (σ * κ ^ (-e)) := by positivity
      calc ‖y κ‖ ≤ C₁ * q * κ ^ (-(2 * γ - 1 / 2)) := hA κ hκ
        _ ≤ C₁ * (σ * (Λ ^ (e - 2 * γ + 1 / 2) * κ ^ (2 * γ - 1 / 2 - e))) *
            κ ^ (-(2 * γ - 1 / 2)) := by rw [hq]; gcongr
        _ = C₁ * Λ ^ (e - 2 * γ + 1 / 2) * (σ * (κ ^ (2 * γ - 1 / 2 - e) *
            κ ^ (-(2 * γ - 1 / 2)))) := by ring
        _ = C₁ * Λ ^ (e - 2 * γ + 1 / 2) * (σ * κ ^ (-e)) := by
            rw [← Real.rpow_add hκp]; ring_nf
        _ ≤ _ := by linarith
    · have h2κ' : 2 * κc ≤ κ := (mul_le_mul_of_nonneg_right hΛ2 hκcp.le).trans hκΛ
      have hmain : ‖κ ^ (2 * γ) • y κ‖ ≤ 6 * σ / (e - 2 * γ) * κ ^ (2 * γ - e) := by
        rcases (norm_nonneg (κ ^ (2 * γ) • y κ)).eq_or_lt with h0 | h0
        · rw [← h0]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg hκp.le _)
        rw [hT0] at hT
        obtain ⟨K, hK⟩ := eventually_atTop.1 (hT.norm.eventually (gt_mem_nhds
          (show ‖(0 : ℂ)‖ < ‖κ ^ (2 * γ) • y κ‖ by rwa [norm_zero])))
        obtain ⟨s, hs, hmax⟩ := (isCompact_Icc (a := κ) (b := max κ K)).exists_isMaxOn
          (nonempty_Icc.2 (le_max_left _ _)) (f := fun t => ‖t ^ (2 * γ) • y t‖)
          fun t ht => (hder t (h2κ'.trans ht.1)).1.continuousAt.norm.continuousWithinAt
        have hall : ∀ t, κ ≤ t → ‖t ^ (2 * γ) • y t‖ ≤ ‖s ^ (2 * γ) • y s‖ := by
          intro t ht
          rcases le_total t (max κ K) with h | h
          · exact hmax ⟨ht, h⟩
          · exact (hK t ((le_max_right _ _).trans h)).le.trans
              (hmax (left_mem_Icc.2 (le_max_left _ _)))
        have hsp : 0 < s := hκp.trans_le hs.1
        obtain ⟨T', hT', hB'⟩ := exists_tendsto_of_deriv_le (k := s)
          (a := fun κ => κ ^ (2 * γ) • y κ)
          (B := fun t => 3 * σ / (e - 2 * γ) * t ^ (2 * γ - e) +
            D * κc * ‖s ^ (2 * γ) • y s‖ * t⁻¹)
          (B' := fun t => 3 * σ * t ^ (2 * γ - e - 1) +
            D * κc * ‖s ^ (2 * γ) • y s‖ * (t ^ 2)⁻¹)
          (fun t ht => (hder t (h2κ'.trans (hs.1.trans ht))).1)
          (fun t ht => by
            have htp : 0 < t := hsp.trans_le ht
            have := (hpow t htp).add ((hasDerivAt_inv htp.ne').const_mul
              (D * κc * ‖s ^ (2 * γ) • y s‖))
            convert this using 1
            ring)
          (fun t ht => by
            refine (hder t (h2κ'.trans (hs.1.trans ht))).2.trans (add_le_add_right ?_ _)
            rw [div_eq_mul_inv, mul_right_comm]
            have htp : 0 < t := hsp.trans_le ht
            gcongr
            exact hall t (hs.1.trans ht))
          (by simpa using hpow0.add (tendsto_inv_atTop_zero.const_mul
            (D * κc * ‖s ^ (2 * γ) • y s‖)))
        have h1 := hB' s le_rfl
        rw [tendsto_nhds_unique hT' hT, zero_sub, norm_neg] at h1
        have h2 : D * κc * ‖s ^ (2 * γ) • y s‖ * s⁻¹ ≤ 1 / 2 * ‖s ^ (2 * γ) • y s‖ := by
          have : D * κc * s⁻¹ ≤ 1 / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hsp]
            linarith [hs.1]
          nlinarith [norm_nonneg (s ^ (2 * γ) • y s)]
        have h3 : ‖s ^ (2 * γ) • y s‖ ≤ 6 * σ / (e - 2 * γ) * s ^ (2 * γ - e) := by
          have : 6 * σ / (e - 2 * γ) = 2 * (3 * σ / (e - 2 * γ)) := by ring
          rw [this]
          linarith
        refine (hall κ le_rfl).trans (h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        exact Real.rpow_le_rpow_of_nonpos hκp hs.1 (by linarith)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hκp.le _)] at hmain
      have h4 : ‖y κ‖ ≤ 6 / (e - 2 * γ) * (σ * κ ^ (-e)) := by
        refine le_of_mul_le_mul_left (hmain.trans (le_of_eq ?_)) (Real.rpow_pos_of_pos hκp (2 * γ))
        rw [show 2 * γ - e = 2 * γ + -e by ring, Real.rpow_add hκp]
        ring
      have h5 : 0 ≤ C₁ * Λ ^ (e - 2 * γ + 1 / 2) * (σ * κ ^ (-e)) := by positivity
      linarith

end MolecularGround
