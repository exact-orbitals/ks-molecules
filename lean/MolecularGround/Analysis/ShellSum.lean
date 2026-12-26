module

public import MolecularGround.Analysis.ShellBound

/-!
# The sum over the shells

A function that has the bound `ShellBound` on every shell is square integrable with the weight
`e^{(D - 1/θ²)|x|}`, and its norm is at most `e^{Cθ}` (`exists_integral_exp_le`).
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-- The exponent `2ca - a³/θ²` is at most `4c²θ`. -/
lemma cube_ge {c a θ : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) (hθ : 0 < θ) :
    2 * c * a ≤ a ^ 3 / θ ^ 2 + 4 * c ^ 2 * θ := by
  obtain ⟨b, rfl⟩ : ∃ b, a = θ * b := ⟨a / θ, by field_simp⟩
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right ha hθ
  have h1 : (θ * b) ^ 3 / θ ^ 2 = θ * b ^ 3 := by field_simp
  rw [h1]
  suffices h : 2 * c * b ≤ b ^ 3 + 4 * c ^ 2 by nlinarith
  rcases le_total b (2 * c) with h2 | h2
  · nlinarith [pow_nonneg hb 3]
  · have h3 : 2 * c ≤ b ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hb, sq_nonneg c]

/-- **The sum over the shells.** -/
theorem exists_integral_exp_le {D C : ℝ} (hD : 0 < D) (hC : 1 ≤ C) {Ψ : Config n → ℂ}
    (hΨ : ∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • Ψ x) 2 volume)
    (h : ∀ ρ ≥ 1, eLpNorm (fun x => Real.exp (D * ‖x‖) • Ψ x) 2
      (volume.restrict {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ}) ≤
        ENNReal.ofReal (Real.exp (C * ρ ^ (1 / 3 : ℝ)))) :
    ∃ C' ≥ 1, ∀ θ ≥ 1, ∫ x, ‖Real.exp ((D - 1 / θ ^ 2) * ‖x‖) • Ψ x‖ ^ 2 ≤
      Real.exp (C' * θ) := by
  have hm : AEStronglyMeasurable Ψ volume := by
    simpa using (hΨ 0 hD).aestronglyMeasurable
  have hsq : Integrable fun x => ‖Ψ x‖ ^ 2 := by
    simpa using (hΨ 0 hD).integrable_norm_pow two_ne_zero
  set M := ∫ x, ‖Ψ x‖ ^ 2 with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
  refine ⟨2 * D + M + 4 * C ^ 2 + 4, by nlinarith [sq_nonneg C], fun θ hθ => ?_⟩
  have hθ0 : 0 < θ := by linarith
  set δ := 1 / θ ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hpt : ∀ x, ‖Real.exp ((D - δ) * ‖x‖) • Ψ x‖ ^ 2 =
      Real.exp (2 * (D - δ) * ‖x‖) * ‖Ψ x‖ ^ 2 := fun x => by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hen : ∀ a (x : Config n), ‖Real.exp (a * ‖x‖) • Ψ x‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp (2 * a * ‖x‖) * ‖Ψ x‖ ^ 2) := fun a x => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      Real.abs_exp, mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hint := (hΨ (D - δ) (by linarith)).integrable_norm_pow two_ne_zero
  -- the unit ball
  have h1 : ∫⁻ x in {x : Config n | ‖x‖ ≤ 1}, ‖Real.exp ((D - δ) * ‖x‖) • Ψ x‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * D) * M) := by
    calc _ ≤ ∫⁻ x in {x : Config n | ‖x‖ ≤ 1}, ENNReal.ofReal (Real.exp (2 * D) * ‖Ψ x‖ ^ 2) := by
          refine setLIntegral_mono' (measurableSet_le measurable_norm measurable_const)
            fun x hx => ?_
          rw [hen]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
            (sq_nonneg _))
          have h2 : ‖x‖ ≤ 1 := hx
          nlinarith [norm_nonneg x, mul_nonneg hδ0.le (norm_nonneg x)]
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (2 * D) * ‖Ψ x‖ ^ 2) := setLIntegral_le_lintegral _ _
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hsq.const_mul _)
            (.of_forall fun x => by positivity), integral_const_mul]
  -- the dyadic shells
  have h2 : ∀ k : ℕ, ∫⁻ x in {x : Config n | 2 ^ k ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * 2 ^ k},
      ‖Real.exp ((D - δ) * ‖x‖) • Ψ x‖ₑ ^ 2 ≤
        ENNReal.ofReal (Real.exp (4 * C ^ 2 * θ) * θ ^ 2 * (1 / 2) ^ k) := fun k => by
    set ρ : ℝ := 2 ^ k with hρ
    have hρ1 : 1 ≤ ρ := one_le_pow₀ (by norm_num)
    set a := ρ ^ (1 / 3 : ℝ) with ha
    have ha3 : a ^ 3 = ρ := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have ha0 : 0 ≤ a := by positivity
    have hS : MeasurableSet {x : Config n | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ} :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    have hae : AEStronglyMeasurable (fun x => Real.exp (D * ‖x‖) • Ψ x)
        (volume.restrict {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ}) :=
      ((Real.continuous_exp.comp (continuous_const.mul
        continuous_norm)).aestronglyMeasurable.smul hm).restrict
    calc _ ≤ ∫⁻ x in {x : Config n | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ},
          ENNReal.ofReal (Real.exp (-(2 * δ * ρ))) * ‖Real.exp (D * ‖x‖) • Ψ x‖ₑ ^ 2 := by
          refine setLIntegral_mono' hS fun x hx => ?_
          rw [hen, hen, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
            (sq_nonneg _))
          nlinarith [mul_le_mul_of_nonneg_left hx.1 hδ0.le]
      _ = ENNReal.ofReal (Real.exp (-(2 * δ * ρ))) * eLpNorm (fun x => Real.exp (D * ‖x‖) • Ψ x) 2
          (volume.restrict {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ}) ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_two_sq hae]
      _ ≤ ENNReal.ofReal (Real.exp (-(2 * δ * ρ))) *
          ENNReal.ofReal (Real.exp (C * a)) ^ 2 := by gcongr; exact h ρ hρ1
      _ ≤ _ := by
          rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← Real.exp_nat_mul, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := cube_ge hC ha0 hθ0
          rw [ha3, div_eq_mul_one_div, ← hδ] at h3
          have h4 : Real.exp (-(δ * ρ)) ≤ θ ^ 2 * (1 / 2) ^ k := by
            have h5 : δ * ρ ≤ Real.exp (δ * ρ) := by linarith [Real.add_one_le_exp (δ * ρ)]
            have h6 : θ ^ 2 * (1 / 2) ^ k = (δ * ρ)⁻¹ := by
              rw [hδ, hρ, one_div, one_div, mul_inv, inv_inv, inv_pow]
            rw [h6, Real.exp_neg]
            exact inv_anti₀ (by positivity) h5
          calc _ ≤ Real.exp (4 * C ^ 2 * θ + -(δ * ρ)) := by
                refine Real.exp_le_exp.2 ?_
                push_cast
                nlinarith
            _ ≤ _ := by
                rw [Real.exp_add, mul_assoc _ (θ ^ 2)]
                exact mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg _)
  have h3 : ∫⁻ x, ‖Real.exp ((D - δ) * ‖x‖) • Ψ x‖ₑ ^ 2 ≤ ENNReal.ofReal
      (Real.exp (2 * D) * M + Real.exp (4 * C ^ 2 * θ) * θ ^ 2 * 2) := by
    have hcov : (univ : Set (Config n)) ⊆ {x | ‖x‖ ≤ 1} ∪
        ⋃ k : ℕ, {x | 2 ^ k ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * 2 ^ k} := fun x _ => by
      rcases le_total ‖x‖ 1 with hx | hx
      · exact .inl hx
      · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hx one_lt_two
        exact .inr (mem_iUnion.2 ⟨k, hk, (hk'.trans_eq (pow_succ' 2 k)).le⟩)
    have hsum := (hasSum_geometric_two.mul_left (Real.exp (4 * C ^ 2 * θ) * θ ^ 2))
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← setLIntegral_univ]
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans (add_le_add h1 ?_))
    refine (lintegral_iUnion_le _ _).trans ((tsum_le_tsum h2).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]
  have h4 : ∫ x, ‖Real.exp ((D - δ) * ‖x‖) • Ψ x‖ ^ 2 ≤
      Real.exp (2 * D) * M + Real.exp (4 * C ^ 2 * θ) * θ ^ 2 * 2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x => sq_nonneg _)]
    refine (lintegral_congr fun x => ?_).trans_le h3
    rw [hen, hpt]
  refine h4.trans ?_
  have e1 : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have e2 : θ ^ 2 ≤ Real.exp (2 * θ) := by
    have h5 : θ ≤ Real.exp θ := by linarith [Real.add_one_le_exp θ]
    calc θ ^ 2 ≤ Real.exp θ ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have e3 : 2 ≤ Real.exp θ := by linarith [Real.add_one_le_exp θ]
  have e4 : Real.exp (2 * D) * M ≤ Real.exp ((2 * D + M) * θ) := by
    calc _ ≤ Real.exp (2 * D) * Real.exp M := by gcongr
      _ = Real.exp (2 * D + M) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hθ)
  have e5 : Real.exp (4 * C ^ 2 * θ) * θ ^ 2 * 2 ≤ Real.exp ((4 * C ^ 2 + 3) * θ) := by
    calc _ ≤ Real.exp (4 * C ^ 2 * θ) * Real.exp (2 * θ) * Real.exp θ := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have e6 : 1 ≤ Real.exp ((2 * D + M) * θ) := Real.one_le_exp (by positivity)
  have e7 : 1 ≤ Real.exp ((4 * C ^ 2 + 3) * θ) := Real.one_le_exp (by positivity)
  calc _ ≤ Real.exp ((2 * D + M) * θ) + Real.exp ((4 * C ^ 2 + 3) * θ) := add_le_add e4 e5
    _ ≤ Real.exp ((2 * D + M) * θ) * Real.exp ((4 * C ^ 2 + 3) * θ) * 2 := by nlinarith
    _ ≤ Real.exp ((2 * D + M) * θ) * Real.exp ((4 * C ^ 2 + 3) * θ) * Real.exp θ := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

end MolecularGround
