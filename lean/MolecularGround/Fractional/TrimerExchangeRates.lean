module

public import MolecularGround.Fractional.TrimerExchangeBridge

/-! Absolute to relative errors in the two-time exchange comparison. -/

open Filter Topology MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

/-- Three low-block compression estimates and the three-cycle matrix entry
at one time. The upper bound is uniform across the two observation times. -/
structure CycleEstimate (D c C a b A₀ Aₐ Aᵦ t : ℝ) where
  m₀ : ℝ
  mₐ : ℝ
  mᵦ : ℝ
  entry : ℝ
  character : 6 * entry = m₀ + mₐ - 2 * mᵦ
  plateau : |entry| ≤ Real.exp (-3 * D + C * √D)
  trivial : |m₀ - A₀| ≤ C * Real.exp (-c * t)
  alternating : |mₐ - Aₐ * Real.exp (-(t*a))| ≤ C * Real.exp (-c * t)
  standard : |mᵦ - Aᵦ * Real.exp (-(t*b))| ≤ C * Real.exp (-c * t)

/-- Constants are chosen before the common separation threshold. -/
structure ExchangeRates (D M c C p a b : ℝ) where
  A₀ : ℝ
  Aₐ : ℝ
  Aᵦ : ℝ
  alternating_lower : D ^ (-p) * Real.exp (-2 * D) ≤ a
  standard_nonneg : 0 ≤ b
  standard_upper : b ≤ C / D ^ 4
  alternating_weight : |Aₐ - 1| ≤ C / D ^ 4
  standard_weight : |Aᵦ - 1| ≤ C / D ^ 4
  first : CycleEstimate D c C a b A₀ Aₐ Aᵦ (M*D)
  second : CycleEstimate D c C a b A₀ Aₐ Aᵦ (2*(M*D))

variable {D M c C p a b A₀ Aₐ Aᵦ t : ℝ}

theorem CycleEstimate.absolute (h : CycleEstimate D c C a b A₀ Aₐ Aᵦ t)
    (hD : 0 < D) (hL : (2*C)^2 ≤ D) (hC : 0 ≤ C) (ht : 4 * D ≤ c * t) :
    |A₀ + Aₐ * Real.exp (-(t*a)) - 2 * Aᵦ * Real.exp (-(t*b))| ≤
      (6 + 4*C) * Real.exp (-5/2 * D) := by
  have hs : 2 * C ≤ √D := by
    nlinarith [Real.sq_sqrt hD.le, Real.sqrt_nonneg D]
  have h1 := h.plateau.trans (Real.exp_le_exp.mpr
    (show -3 * D + C * √D ≤ -5/2 * D by
      nlinarith [Real.sq_sqrt hD.le, mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg D)]))
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -c*t ≤ -5/2 * D by linarith)) hC
  rw [abs_le] at h1 ⊢
  have h3 := abs_le.mp (h.trivial.trans h2)
  have h4 := abs_le.mp (h.alternating.trans h2)
  have h5 := abs_le.mp (h.standard.trans h2)
  constructor <;> linarith [h.character]

private theorem eventually_relative (p C : ℝ) :
    ∀ᶠ D : ℝ in atTop, (6 + 4*C) * Real.exp (-5/2 * D) ≤
      D ^ (-p) * Real.exp (-2 * D) / 16 := by
  have ht : Tendsto (fun D : ℝ => (6 + 4*C) * (D ^ p * Real.exp (-(1/2)*D)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1/2)
      (by norm_num)).const_mul (6 + 4*C)
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/16 by norm_num))] with D hD h
  have e := mul_le_mul_of_nonneg_right h.le
    (show 0 ≤ D ^ (-p) * Real.exp (-2 * D) by positivity)
  have hmul : D ^ p * D ^ (-p) = 1 := by rw [Real.rpow_neg hD.le, mul_inv_cancel₀ (by positivity)]
  calc
    _ = (6 + 4*C) * (D ^ p * D ^ (-p)) *
        (Real.exp (-(1/2)*D) * Real.exp (-2*D)) := by
      rw [hmul, mul_one, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by linarith

/-- One threshold controls both times, every orientation and every choice
of the two gaps obeying the absolute estimates. -/
theorem eventually_exchangeComparison (hM : 0 < M) (hc : 0 < c) (hC : 0 ≤ C)
    (hMc : 4 ≤ c * M) (p : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ a b : ℝ, ExchangeRates D M c C p a b →
      Nonempty (ExchangeComparison a b) := by
  filter_upwards [eventually_relative p C, eventually_ge_atTop ((2*C)^2),
      eventually_ge_atTop (16*C), eventually_ge_atTop (16*M*C),
      eventually_ge_atTop (1/M), eventually_ge_atTop (1:ℝ)]
    with D hrel hL hC₁ hC₂ hM₁ hD a b h
  have hd : 0 < D := by linarith
  have htime : 1 ≤ M * D := by rw [mul_comm]; exact (div_le_iff₀ hM).mp hM₁
  have hfirst : 4 * D ≤ c * (M*D) := by rw [← mul_assoc]; gcongr
  have hsecond : 4 * D ≤ c * (2*(M*D)) := hfirst.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)
  have hpow (k : ℕ) (hk : 1 ≤ k) : D ≤ D ^ k := by
    simpa using pow_le_pow_right₀ hD hk
  have hwt : C / D ^ 4 ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hpow 4 (by decide)]
  have hsmall : M * D * b ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_left h.standard_upper (by positivity : 0 ≤ M*D)).trans ?_
    field_simp
    linarith [hpow 3 (by decide)]
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h.alternating_lower
  have herror := hrel.trans (div_le_div_of_nonneg_right
    (h.alternating_lower.trans (le_mul_of_one_le_left ha.le htime)) (by norm_num))
  refine ⟨⟨M*D, h.A₀, h.Aₐ, h.Aᵦ, by positivity, ha, h.standard_nonneg, hsmall,
    by linarith [(abs_le.mp h.alternating_weight).2],
    by linarith [(abs_le.mp h.standard_weight).1],
    (h.first.absolute hd hL hC hfirst).trans herror, ?_⟩⟩
  exact (h.second.absolute hd hL hC hsecond).trans herror

theorem eventually_neutralMember_of_spatial_rates (hM : 0 < M) (hc : 0 < c) (hC : 0 ≤ C)
    (hMc : 4 ≤ c * M) (p : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (E a b : ℝ),
      ExchangeRates D M c C p a b → g.SpatialFloor (E+a) →
      ∀ (f : Config 3 → ℂ) (df : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient f df →
      (∀ᵐ x, f (permute (Equiv.swap 0 1) x) = -f x) →
      0 < (∫ x, ‖f x‖ ^ 2) →
      energyForm g.molecule f df ≤ (E+b) * (∫ x, ‖f x‖ ^ 2) →
      ∃ s : State g.molecule 3, g.IsNeutralMember s := by
  filter_upwards [eventually_exchangeComparison hM hc hC hMc p] with D h g E a b hR F f df hf ho hn he
  obtain ⟨hcomp⟩ := h a b hR
  obtain ⟨hphys⟩ := g.neutralExchange_of_spatial hcomp F hf ho hn he
  exact g.exists_neutralMember_of_exchange hphys

end MolecularGround.Fractional.EquilateralTrimer
