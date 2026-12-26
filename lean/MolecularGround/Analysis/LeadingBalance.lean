module

public import MolecularGround.Analysis.MomentBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The balance of the leading terms in the equation of a moment

A solution of `½ (κ² - κ_c²) y' + γ κ y = κ^{-s} μ + R` that decays faster than the homogeneous
solution `κ^{-2γ}` exists only if `μ` is as small as `R` (`norm_le_of_balance`).
-/

open Filter Topology Set Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

/-- **The balance of the leading terms.** -/
theorem norm_le_of_balance {γ s : ℕ} (hγ : 0 < γ) (hs : 2 * γ < s) {κc δ : ℝ} (hκc : 0 < κc)
    (hδ : 0 ≤ δ) {μ : ℂ} {y y' R : ℝ → ℂ} (hy : ∀ κ, κc ≤ κ → HasDerivAt y (y' κ) κ)
    (heq : ∀ κ, κc ≤ κ → ((κ ^ 2 - κc ^ 2) / 2) • y' κ + (γ * κ) • y κ = κ⁻¹ ^ s • μ + R κ)
    (hR : ∀ κ, κc ≤ κ → ‖R κ‖ ≤ δ * κ⁻¹ ^ s * (κ / κc))
    (h0 : Tendsto (fun κ : ℝ => κ ^ (2 * γ) • y κ) atTop (𝓝 0)) : ‖μ‖ ≤ δ * s / (s - 2 * γ) := by
  by_contra! hlt
  have hs1 : (0 : ℝ) < s - 2 * γ := by
    have : ((2 * γ : ℕ) : ℝ) < s := by exact_mod_cast hs
    push_cast at this
    linarith
  have hμ : 0 < ‖μ‖ := lt_of_le_of_lt (by positivity) hlt
  set w := 2 * δ * ‖μ‖ / (κc * (s - 2 * γ)) with hw
  let Ψ : ℝ → ℝ := fun κ => (κ ^ 2 - κc ^ 2) ^ γ * (inner ℝ μ (y κ) - w * κ⁻¹ ^ s)
  have hd : ∀ κ, κc ≤ κ → HasDerivAt Ψ
      ((γ * (κ ^ 2 - κc ^ 2) ^ (γ - 1) * (2 * κ)) * (inner ℝ μ (y κ) - w * κ⁻¹ ^ s) +
        (κ ^ 2 - κc ^ 2) ^ γ * (inner ℝ μ (y' κ) + w * (s * (κ⁻¹ ^ s / κ)))) κ := by
    intro κ hκ
    have hκ0 : 0 < κ := by linarith
    have h1 : HasDerivAt (fun κ : ℝ => (κ ^ 2 - κc ^ 2) ^ γ)
        (γ * (κ ^ 2 - κc ^ 2) ^ (γ - 1) * (2 * κ)) κ := by
      simpa using ((hasDerivAt_pow 2 κ).sub_const (κc ^ 2)).fun_pow γ
    have h2 : HasDerivAt (fun κ : ℝ => κ⁻¹ ^ s) (-(s * (κ⁻¹ ^ s / κ))) κ := by
      refine ((hasDerivAt_inv hκ0.ne').pow s).congr_deriv ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show 0 < s by omega)
      simp only [zero_add, Nat.add_sub_cancel, pow_succ]
      field_simp
    have h3 : HasDerivAt (fun κ => inner ℝ μ (y κ)) (inner ℝ μ (y' κ)) κ :=
      (innerSL ℝ μ).hasFDerivAt.comp_hasDerivAt κ (hy κ hκ)
    exact (h1.fun_mul (h3.fun_sub (h2.const_mul w))).congr_deriv (by ring)
  have hpos : ∀ κ, κc < κ → 0 < (γ * (κ ^ 2 - κc ^ 2) ^ (γ - 1) * (2 * κ)) *
      (inner ℝ μ (y κ) - w * κ⁻¹ ^ s) +
        (κ ^ 2 - κc ^ 2) ^ γ * (inner ℝ μ (y' κ) + w * (s * (κ⁻¹ ^ s / κ))) := by
    intro κ hκ
    have hκ0 : 0 < κ := by linarith
    have hD : 0 < κ ^ 2 - κc ^ 2 := by nlinarith
    have hp : 0 < κ⁻¹ ^ s := by positivity
    have h1 := congrArg (fun z => inner ℝ μ z) (heq κ hκ.le)
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 : -(‖μ‖ * (δ * κ⁻¹ ^ s * (κ / κc))) ≤ inner ℝ μ (R κ) := by
      have := (abs_real_inner_le_norm μ (R κ)).trans
        (mul_le_mul_of_nonneg_left (hR κ hκ.le) hμ.le)
      exact (abs_le.1 this).1
    set p := κ⁻¹ ^ s
    have h3 : (κ ^ 2 - κc ^ 2) ^ γ = (κ ^ 2 - κc ^ 2) ^ (γ - 1) * (κ ^ 2 - κc ^ 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hγ]
    rw [h3]
    have h4 : 0 < p * (2 * ‖μ‖ * (‖μ‖ - δ * s / (s - 2 * γ) * (κc / κ))) := by
      refine mul_pos hp (mul_pos (by positivity) (sub_pos.2 (lt_of_le_of_lt ?_ hlt)))
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hκ0).2 hκ.le)
    have h5 : p * (2 * ‖μ‖ * (‖μ‖ - δ * s / (s - 2 * γ) * (κc / κ))) =
        2 * (p * ‖μ‖ ^ 2 - ‖μ‖ * (δ * p * (κ / κc))) +
          w * p * (s * (κ ^ 2 - κc ^ 2) / κ - 2 * γ * κ) := by
      rw [hw]
      field_simp
      ring
    have h6 : 0 < 2 * γ * κ * (inner ℝ μ (y κ) - w * p) +
        (κ ^ 2 - κc ^ 2) * (inner ℝ μ (y' κ) + w * (s * (p / κ))) := by
      have h7 : w * p * (s * (κ ^ 2 - κc ^ 2) / κ - 2 * γ * κ) =
        (κ ^ 2 - κc ^ 2) * (w * (s * (p / κ))) - 2 * γ * κ * (w * p) := by ring
      rw [h5, h7] at h4
      linarith
    calc 0 < (κ ^ 2 - κc ^ 2) ^ (γ - 1) * (2 * γ * κ * (inner ℝ μ (y κ) - w * p) +
        (κ ^ 2 - κc ^ 2) * (inner ℝ μ (y' κ) + w * (s * (p / κ)))) := by positivity
      _ = _ := by ring
  have hmono : StrictMonoOn Ψ (Ici κc) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici κc)
      (fun κ hκ => (hd κ hκ).continuousAt.continuousWithinAt) fun κ hκ => ?_
    rw [interior_Ici] at hκ
    rw [(hd κ (le_of_lt hκ)).deriv]
    exact hpos κ hκ
  have hc : Ψ κc = 0 := by simp [Ψ, hγ.ne']
  have hlim : Tendsto Ψ atTop (𝓝 0) := by
    have h1 : Tendsto (fun κ : ℝ => inner ℝ μ (κ ^ (2 * γ) • y κ) - w * κ⁻¹ ^ (s - 2 * γ)) atTop
        (𝓝 0) := by
      have h2 := (innerSL ℝ μ).continuous.tendsto 0 |>.comp h0
      have h3 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (s - 2 * γ)).const_mul w
      simpa [show s - 2 * γ ≠ 0 by omega] using h2.sub h3
    refine squeeze_zero_norm' (a := fun κ : ℝ => ‖inner ℝ μ (κ ^ (2 * γ) • y κ) -
      w * κ⁻¹ ^ (s - 2 * γ)‖) ?_ (by simpa using h1.norm)
    filter_upwards [eventually_ge_atTop κc] with κ hκ
    have hκ0 : 0 < κ := by linarith
    have h2 : κ⁻¹ ^ (s - 2 * γ) = κ ^ (2 * γ) * κ⁻¹ ^ s := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hs
      rw [show 2 * γ + d + 1 - 2 * γ = d + 1 by omega, add_assoc, pow_add κ⁻¹ (2 * γ), ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hκ0.ne', one_pow, one_mul]
    have h3 : inner ℝ μ (κ ^ (2 * γ) • y κ) - w * κ⁻¹ ^ (s - 2 * γ) =
        κ ^ (2 * γ) * (inner ℝ μ (y κ) - w * κ⁻¹ ^ s) := by
      rw [h2, real_inner_smul_right]; ring
    rw [h3, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (pow_nonneg (by nlinarith) _), Real.norm_of_nonneg (by positivity),
      pow_mul]
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) _
  have h1 : 0 < Ψ (κc + 1) := by
    rw [← hc]; exact hmono self_mem_Ici (by simp) (by linarith)
  have h2 : Ψ (κc + 1) ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop (κc + 1)).mono
    fun κ hκ => hmono.monotoneOn (by simp) (mem_Ici.2 (by linarith)) hκ)
  linarith

lemma isBigO_of_tendsto_pow_mul {f : ℝ → ℂ} {s : ℕ} {μ : ℂ}
    (hf : Tendsto (fun κ : ℝ => (κ : ℂ) ^ s * f κ) atTop (𝓝 μ)) :
    f =O[atTop] fun κ : ℝ => κ ^ (-((s : ℝ) + 0)) := by
  have h1 : (fun κ : ℝ => ((κ⁻¹ ^ s : ℝ) : ℂ)) =O[atTop] fun κ : ℝ => κ ^ (-((s : ℝ) + 0)) :=
    IsBigO.of_bound 1 (by
      filter_upwards [eventually_gt_atTop 0] with κ hκ
      rw [add_zero, Real.rpow_neg hκ.le, Real.rpow_natCast, inv_pow, one_mul, Complex.norm_real])
  refine (h1.mul (hf.isBigO_one ℝ)).congr' ?_ (Eventually.of_forall fun κ => mul_one _)
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  have h6 : ((κ⁻¹ ^ s * κ ^ s : ℝ) : ℂ) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow]; simp
  push_cast at h6 ⊢
  linear_combination (f κ) * h6

/-- If the solutions `y_p` of `½ (κ² - κ_c²) y' + (γ κ - Z) y = f + R_p` decay faster than the
homogeneous solution, `f` does not depend on `p` and `R_p` is small for large `κ_c`, then the
leading coefficient of `f` is zero. -/
theorem eq_zero_of_balance {P : Type*} {κc : P → ℝ} (hκc : ∀ M, ∃ p, M ≤ κc p) {γ s : ℕ}
    (hγ : 0 < γ) (hs : 2 * γ < s) {Z K : ℝ} (hK : 1 ≤ K) {μ : ℂ} {f : ℝ → ℂ}
    (hf : Tendsto (fun κ : ℝ => (κ : ℂ) ^ s * f κ) atTop (𝓝 μ)) {y y' R : P → ℝ → ℂ}
    (hy : ∀ p κ, κc p ≤ κ → HasDerivAt (y p) (y' p κ) κ)
    (heq : ∀ p κ, κc p ≤ κ →
      ((κ ^ 2 - κc p ^ 2) / 2) • y' p κ + (γ * κ - Z) • y p κ = f κ + R p κ)
    (hR : IsSmall κc (fun p => K * κc p ^ (-1 : ℝ)) (1 / 4) s R)
    (h0 : ∀ p, Tendsto (fun κ : ℝ => κ ^ (2 * γ) • y p κ) atTop (𝓝 0)) : μ = 0 := by
  have hs1 : (2 * γ + 1 : ℝ) ≤ s := by exact_mod_cast hs
  have hf1 : f =O[atTop] fun κ : ℝ => κ ^ (-((s : ℝ) + 0)) := isBigO_of_tendsto_pow_mul hf
  have hw : ∀ p, 1 ≤ κc p → K * κc p ^ (-1 : ℝ) ≤ K := fun p hp =>
    mul_le_of_le_one_right (by linarith) (Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num))
  have hy1 : IsSmall κc (fun _ => K) (1 / 4) (s + 1) y := by
    refine IsSmall.of_equation (γ := γ) (Z := Z) (κ₀ := 0) (S := fun p κ => f κ + R p κ)
      (by exact_mod_cast hγ) (fun p _ => ⟨fun κ hκ => (hy p κ hκ).differentiableAt, fun κ hκ => by
        rw [(hy p κ hκ).deriv]; exact heq p κ hκ⟩) ?_ (by linarith) fun _ => ⟨0, fun p _ => ?_⟩
    · rw [add_sub_cancel_right]
      refine IsSmall.add ?_ (hR.mono_weight hw)
      simpa using IsSmall.of_decay (κc := κc) (θ := 1 / 4) hK (by norm_num) hf1
    · refine (h0 p).congr fun κ => ?_
      rw [← Real.rpow_natCast]; push_cast; rfl
  obtain ⟨κ₁, C₁, h1, hC₁, hR⟩ := hR
  obtain ⟨κ₂, C₂, h2, hC₂, hy1⟩ := hy1
  have key : ∀ δ > 0, ‖μ‖ ≤ δ * s / (s - 2 * γ) := by
    intro δ hδ
    obtain ⟨κ₃, h3⟩ := Metric.tendsto_atTop.1 hf (δ / 2) (by positivity)
    obtain ⟨p, hp⟩ := hκc (max (max κ₁ κ₂) (max κ₃ (2 * (C₁ * K + |Z| * (C₂ * K)) / δ)))
    simp only [max_le_iff] at hp
    obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
    have hκ1 : 1 ≤ κc p := h1.trans hp1
    have hκ0 : 0 < κc p := by linarith
    refine norm_le_of_balance (y := y p) (y' := y' p) hγ hs hκ0 hδ.le (hy p)
      (R := fun κ => (f κ - κ⁻¹ ^ s • μ) + (R p κ + Z • y p κ)) (fun κ hκ => ?_)
      (fun κ hκ => ?_) (h0 p)
    · have h5 := heq p κ hκ
      rw [sub_smul] at h5
      linear_combination h5
    have hκ' : 0 < κ := by linarith
    have hκ'' : 1 ≤ κ := by linarith
    have hpow : κ ^ (-(s : ℝ)) = κ⁻¹ ^ s := by
      rw [Real.rpow_neg hκ'.le, Real.rpow_natCast, inv_pow]
    have hx : 1 ≤ κ / κc p := (one_le_div hκ0).2 hκ
    have hx1 : (κ / κc p) ^ (1 / 4 : ℝ) ≤ κ / κc p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have e1 : ‖f κ - κ⁻¹ ^ s • μ‖ ≤ δ / 2 * κ⁻¹ ^ s * (κ / κc p) := by
      have h5 : f κ - κ⁻¹ ^ s • μ = κ⁻¹ ^ s • ((κ : ℂ) ^ s * f κ - μ) := by
        have h6 : ((κ⁻¹ ^ s * κ ^ s : ℝ) : ℂ) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hκ'.ne', one_pow]; simp
        simp only [Complex.real_smul]
        push_cast at h6 ⊢
        linear_combination -(f κ) * h6
      rw [h5, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      calc _ ≤ κ⁻¹ ^ s * (δ / 2) := by gcongr; exact (h3 κ (hp3.trans hκ)).le
        _ ≤ κ⁻¹ ^ s * (δ / 2) * (κ / κc p) := le_mul_of_one_le_right (by positivity) hx
        _ = _ := by ring
    have e2 : ‖R p κ‖ ≤ C₁ * K / κc p * κ⁻¹ ^ s * (κ / κc p) := by
      refine (hR p hp1 κ hκ).trans ?_
      dsimp only
      rw [hpow, Real.rpow_neg_one]
      calc _ ≤ C₁ * (K * (κc p)⁻¹) * ((κ / κc p) * κ⁻¹ ^ s) := by gcongr
        _ = _ := by ring
    have e3 : ‖Z • y p κ‖ ≤ |Z| * (C₂ * K) / κc p * κ⁻¹ ^ s * (κ / κc p) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hy1 p hp2 κ hκ) (abs_nonneg Z)).trans ?_
      rw [neg_add, Real.rpow_add hκ', hpow, Real.rpow_neg_one]
      calc _ ≤ |Z| * (C₂ * K * ((κ / κc p) * (κ⁻¹ ^ s * (κc p)⁻¹))) := by gcongr
        _ = _ := by ring
    have e4 : (C₁ * K + |Z| * (C₂ * K)) / κc p ≤ δ / 2 := by
      rw [div_le_iff₀ hδ] at hp4
      rw [div_le_iff₀ hκ0]
      linarith
    calc _ ≤ δ / 2 * κ⁻¹ ^ s * (κ / κc p) + (C₁ * K / κc p * κ⁻¹ ^ s * (κ / κc p) +
          |Z| * (C₂ * K) / κc p * κ⁻¹ ^ s * (κ / κc p)) :=
          (norm_add_le _ _).trans (add_le_add e1 ((norm_add_le _ _).trans (add_le_add e2 e3)))
      _ = (δ / 2 + (C₁ * K + |Z| * (C₂ * K)) / κc p) * κ⁻¹ ^ s * (κ / κc p) := by ring
      _ ≤ (δ / 2 + δ / 2) * κ⁻¹ ^ s * (κ / κc p) := by gcongr
      _ = _ := by ring
  have hs0 : (0 : ℝ) < s - 2 * γ := by linarith
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have hs2 : (0 : ℝ) < s := by exact_mod_cast (Nat.zero_le _).trans_lt hs
  refine (key (ε * (s - 2 * γ) / s) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

end MolecularGround
