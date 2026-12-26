module

public import MolecularGround.Analysis.UnitSolution

/-!
# A strict inequality for the gradient of the unit vectors

Let `u` solve the equation of the unit vectors, and let one coordinate `p = ⟨e, u⟩` with `|e| ≤ 1`
satisfy `|p| ≥ m > 0` on a ball. The equation, tested with `|f|² p / ((1 + κ) p² - κ) e` for
`κ = m²`, gives
`∫ ρ |∇u|² |f|² ≤ (1 + κ)⁻¹ ∫ ρ |∇f|² + C ∫ ρ |f|²`
for every `f` with support in the ball (`IsUnitSolution.exists_gradient_inequality`). The factor of
the first integral is less than one.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {ρ : R3 → ℝ} {D : H →L[ℝ] H} {u z : R3 → H} {du dz : Fin 3 → R3 → H}

namespace IsUnitSolution

omit [CompleteSpace H] in
lemma locallyMemLp_gradient_sq (h : IsUnitSolution ρ D u du) :
    LocallyMemLp Set.univ (fun x => ∑ a, ‖du a x‖ ^ 2) 1 :=
  .sum fun a _ => (h.isLocalH1.gradient a).sq_norm

/-- The integral in the equation converges. -/
lemma integrable_equation (h : IsUnitSolution ρ D u du) (hρ : Continuous ρ)
    (hz : IsLocalH1 Set.univ z dz) (hc : HasCompactSupport z) :
    Integrable fun x => ρ x * (∑ a, ⟪dz a x, du a x⟫_ℝ -
      (∑ a, ‖du a x‖ ^ 2 - 2 * ⟪D (u x), u x⟫_ℝ) * ⟪z x, u x⟫_ℝ - 2 * ⟪z x, D (u x)⟫_ℝ) := by
  have hu := h.isLocalH1.bounded
  have hDu := hu.clm D
  have h1 : LocallyMemLp Set.univ (fun x => ∑ a, ⟪dz a x, du a x⟫_ℝ) 1 :=
    .sum fun a _ => (hz.gradient a).inner (h.isLocalH1.gradient a)
  have h2 : LocallyMemLp Set.univ (fun x => ∑ a, ‖du a x‖ ^ 2 - 2 * ⟪D (u x), u x⟫_ℝ) 1 :=
    h.locallyMemLp_gradient_sq.sub (((hDu.inner (r := ∞) hu).const_mul 2).mono_exponent le_top)
  have h3 : LocallyMemLp Set.univ (fun x => 2 * ⟪z x, D (u x)⟫_ℝ) 1 :=
    ((hz.bounded.inner (r := ∞) hDu).const_mul 2).mono_exponent le_top
  refine ((LocallyMemLp.of_continuousOn (p := ∞) hρ.continuousOn).mul ((h1.sub (h2.mul (r := 1)
    (hz.bounded.inner (r := ∞) hu))).sub h3)).integrable_of_eq_zero hc.isCompact ?_
  filter_upwards [ae_all_iff.2 hz.gradient_eq_zero] with x hx hx'
  simp [hx _ hx', image_eq_zero_of_notMem_tsupport hx']

omit [CompleteSpace H] in
/-- The terms with derivatives, for `b = p / w`. -/
private lemma gradient_term_le {κ p q w n t y : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hw' : w = (1 + κ) * p ^ 2 - κ) (hy : |y| ≤ n * t) :
    (n ^ 2 * (p * (-(w ^ 2)⁻¹ * ((1 + κ) * (p * q + q * p))) + q * w⁻¹) + 2 * y * (p * w⁻¹)) * q ≤
      (1 + κ)⁻¹ * t ^ 2 := by
  set b := p * w⁻¹ with hb
  have h1 : w⁻¹ = (1 + κ) * b ^ 2 - κ * w⁻¹ ^ 2 := by
    rw [hb]
    field_simp
    linarith
  have h2 : (n ^ 2 * (p * (-(w ^ 2)⁻¹ * ((1 + κ) * (p * q + q * p))) + q * w⁻¹) + 2 * y * b) * q =
      -((1 + κ) * (n * (b * q)) ^ 2) - κ * (n * q * w⁻¹) ^ 2 + 2 * (y * (b * q)) := by
    have h3 : (w ^ 2)⁻¹ = w⁻¹ ^ 2 := (inv_pow w 2).symm
    have h4 : n ^ 2 * (p * (-(w ^ 2)⁻¹ * ((1 + κ) * (p * q + q * p))) + q * w⁻¹) =
        n ^ 2 * q * (w⁻¹ - 2 * (1 + κ) * b ^ 2) := by
      rw [h3, hb]
      ring
    rw [h4]
    nth_rewrite 1 [h1]
    ring
  have h5 : y * (b * q) ≤ t * (n * |b * q|) := by
    calc y * (b * q) ≤ |y| * |b * q| := (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ n * t * |b * q| := mul_le_mul_of_nonneg_right hy (abs_nonneg _)
      _ = t * (n * |b * q|) := by ring
  have h6 : (n * (b * q)) ^ 2 = (n * |b * q|) ^ 2 := by rw [mul_pow, mul_pow n, sq_abs]
  have h7 : 2 * (t * (n * |b * q|)) ≤ (1 + κ)⁻¹ * t ^ 2 + (1 + κ) * (n * |b * q|) ^ 2 := by
    have h8 : 0 ≤ (1 + κ)⁻¹ * (t - (1 + κ) * (n * |b * q|)) ^ 2 := by positivity
    have h9 : (1 + κ)⁻¹ * (t - (1 + κ) * (n * |b * q|)) ^ 2 =
        (1 + κ)⁻¹ * t ^ 2 - 2 * (t * (n * |b * q|)) + (1 + κ) * (n * |b * q|) ^ 2 := by
      field_simp
      ring
    linarith
  rw [h2, h6]
  nlinarith [mul_nonneg hκ.le (sq_nonneg (n * q * w⁻¹))]

/-- **The strict inequality.** -/
theorem exists_gradient_inequality (h : IsUnitSolution ρ D u du) (hρ : Continuous ρ)
    (h0 : ∀ x, 0 < ρ x) {e : H} (he : ‖e‖ ≤ 1) {R m : ℝ} (hm : 0 < m)
    (hp : ∀ᵐ x, ‖x‖ < R → m ≤ |⟪e, u x⟫_ℝ|) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧ ∀ (f : R3 → F) (df : Fin 3 → R3 → F),
      IsLocalH1 Set.univ f df → HasCompactSupport f → tsupport f ⊆ ball 0 R →
      Integrable (fun x => ρ x * ((∑ a, ‖du a x‖ ^ 2) * ‖f x‖ ^ 2)) ∧
      ∫ x, ρ x * ((∑ a, ‖du a x‖ ^ 2) * ‖f x‖ ^ 2) ≤
        θ * (∫ x, ρ x * ∑ a, ‖df a x‖ ^ 2) + C * ∫ x, ρ x * ‖f x‖ ^ 2 := by
  set κ := m ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set δ := κ * κ with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Φ, C, h1, h2, h3, h4⟩ := exists_smooth_inv hδ0
  have hu := h.isLocalH1
  -- the test function
  have p1 := hu.clm (innerSL ℝ e)
  have p2 := ((p1.mul isOpen_univ p1).const_smul (1 + κ)).sub (.const κ)
  have p3 := p1.mul isOpen_univ (p2.comp isOpen_univ h1 h2 h3)
  refine ⟨(1 + κ)⁻¹, 4 * ‖D‖ / δ, by positivity, inv_lt_one_of_one_lt₀ (by linarith),
    by positivity, fun f df hf hc hs => ?_⟩
  have p4 := ((hf.inner isOpen_univ hf).mul isOpen_univ p3).smul isOpen_univ (.const e)
  have hfc : ∀ x, x ∉ tsupport f → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have e1 := h.equation _ _ p4 (hc.mono' fun x hx => subset_tsupport _ fun h => hx (by simp [h]))
  have i0 := h.integrable_equation hρ p4
    (hc.mono' fun x hx => subset_tsupport _ fun h => hx (by simp [h]))
  have lρ : LocallyMemLp Set.univ ρ ∞ := .of_continuousOn hρ.continuousOn
  have i1 : Integrable fun x => ρ x * ((∑ a, ‖du a x‖ ^ 2) * ‖f x‖ ^ 2) := by
    have := hf.bounded.norm
    simp only [sq ‖f _‖]
    exact (lρ.mul (h.locallyMemLp_gradient_sq.mul (r := 1)
      (this.mul (r := ∞) this))).integrable_of_eq_zero hc.isCompact
      (ae_of_all _ fun x hx => by simp [hfc x hx])
  have i2 : Integrable fun x => ρ x * ∑ a, ‖df a x‖ ^ 2 :=
    (lρ.mul (r := 1) (.sum fun a _ => (hf.gradient a).sq_norm)).integrable_of_eq_zero
      hc.isCompact ((ae_all_iff.2 hf.gradient_eq_zero).mono fun x hx hx' => by simp [hx _ hx'])
  have i3 : Integrable fun x => ρ x * ‖f x‖ ^ 2 :=
    (lρ.mul (r := 1) hf.memLp_two.sq_norm).integrable_of_eq_zero hc.isCompact
      (ae_of_all _ fun x hx => by simp [hfc x hx])
  refine ⟨i1, ?_⟩
  have i4 : Integrable fun x => (1 + κ)⁻¹ * (ρ x * ∑ a, ‖df a x‖ ^ 2) +
      4 * ‖D‖ / δ * (ρ x * ‖f x‖ ^ 2) := (i2.const_mul _).add (i3.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i3.const_mul _),
    ← sub_nonneg, ← integral_sub i4 i1, ← e1]
  refine integral_mono_ae i0 (i4.sub i1) ?_
  filter_upwards [hp, h.norm_eq] with x hx hx1
  by_cases hxR : x ∈ tsupport f
  swap
  · simp only [hfc x hxR, inner_zero_left, zero_mul, zero_smul, norm_zero, inner_zero_right,
      add_zero, mul_zero, Finset.sum_const_zero, sub_zero]
    simp only [zero_pow two_ne_zero, mul_zero, add_zero, sub_zero]
    have := h0 x
    positivity
  have hpm := hx (by simpa using hs hxR)
  set p := ⟪e, u x⟫_ℝ with hpdef
  have p5 : |p| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rw [hx1, mul_one]; exact he)
  have p6 : κ ≤ p ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ hm.le hpm 2
  have p7 : p ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) p5
  set w := (1 + κ) * p ^ 2 - κ with hw
  have w1 : δ ≤ w := by rw [hw, hδ]; nlinarith
  have w0 : 0 < w := hδ0.trans_le w1
  have hΦ := h4 w w1
  have hww : (1 + κ) * (p * p) - κ = w := by rw [hw, sq]
  have w2 : w⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ0 w1
  -- the terms with derivatives
  have t1 := fun a => gradient_term_le (q := ⟪e, du a x⟫_ℝ) hκ0 w0 hw
    (abs_real_inner_le_norm (f x) (df a x))
  have t2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => t1 a
  rw [← Finset.mul_sum] at t2
  -- the other terms
  have t3 : 1 ≤ p * (p * w⁻¹) := by
    rw [← mul_assoc, ← sq, ← div_eq_mul_inv, one_le_div w0, hw]
    nlinarith
  have t4 : |p * w⁻¹| ≤ δ⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 w0)]
    exact (mul_le_of_le_one_left (inv_nonneg.2 w0.le) p5).trans w2
  have t5 : ‖D (u x)‖ ≤ ‖D‖ := by simpa [hx1] using D.le_opNorm (u x)
  have t6 : |⟪D (u x), u x⟫_ℝ| ≤ ‖D‖ :=
    (abs_real_inner_le_norm _ _).trans (by rwa [hx1, mul_one])
  have t7 : |⟪e, D (u x)⟫_ℝ| ≤ ‖D‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he |>.trans t5)
  have t8 : 2 * ⟪D (u x), u x⟫_ℝ * (p * w⁻¹ * p) - 2 * (p * w⁻¹ * ⟪e, D (u x)⟫_ℝ) ≤
      4 * ‖D‖ / δ := by
    have s1 : |⟪D (u x), u x⟫_ℝ * (p * w⁻¹ * p)| ≤ ‖D‖ * δ⁻¹ := by
      rw [abs_mul, abs_mul (p * w⁻¹)]
      exact mul_le_mul t6 ((mul_le_of_le_one_right (abs_nonneg _) p5).trans t4) (by positivity)
        (norm_nonneg _)
    have s2 : |p * w⁻¹ * ⟪e, D (u x)⟫_ℝ| ≤ δ⁻¹ * ‖D‖ := by
      rw [abs_mul]
      exact mul_le_mul t4 t7 (abs_nonneg _) (by positivity)
    rw [div_eq_mul_inv]
    linarith [(abs_le.1 s1).2, (abs_le.1 s2).1]
  have t9 : 0 ≤ ∑ a, ‖du a x‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have t10 := mul_le_mul_of_nonneg_left t3 (mul_nonneg t9 (sq_nonneg ‖f x‖))
  have t11 := mul_le_mul_of_nonneg_left t8 (sq_nonneg ‖f x‖)
  have t12 : ∀ a, ⟪f x, df a x⟫_ℝ + ⟪df a x, f x⟫_ℝ = 2 * ⟪f x, df a x⟫_ℝ := fun a => by
    rw [real_inner_comm (f x)]
    ring
  simp only [innerSL_apply_apply, ← hpdef, hww, hΦ.1, hΦ.2, smul_zero, zero_add, sub_zero,
    real_inner_smul_left, real_inner_self_eq_norm_sq, t12, smul_eq_mul]
  have t13 := mul_nonneg (h0 x).le (sub_nonneg.2 (add_le_add (add_le_add t2 t10) t11))
  rw [← sub_nonneg]
  refine t13.trans (le_of_eq ?_)
  ring

end IsUnitSolution

end MolecularGround
