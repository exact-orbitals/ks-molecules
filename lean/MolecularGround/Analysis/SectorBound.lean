module

public import MolecularGround.Analysis.HalfDisc
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# A maximum principle in a sector

A holomorphic function on a sector between the real axis and a ray close to the imaginary axis, with
different bounds on the axis, on the ray and on the inner arc, is compared with explicit powers
(`norm_le_of_sector`). The bound on the axis enters with a factor that is as small as `Re κ / |κ|`.
-/

open Filter Topology

@[expose] public noncomputable section

namespace MolecularGround

/-- The function `e^{iφ} κ^α`. -/
def turnedPower (α φ : ℝ) (κ : ℂ) : ℂ := Complex.exp (α * Complex.log κ + φ * Complex.I)

lemma re_turnedPower (α φ : ℝ) {κ : ℂ} (hκ : κ ≠ 0) :
    (turnedPower α φ κ).re = ‖κ‖ ^ α * Real.cos (α * κ.arg + φ) := by
  rw [turnedPower, Complex.exp_re, Real.rpow_def_of_pos (norm_pos_iff.2 hκ)]
  simp [Complex.log_re, Complex.log_im, mul_comm]

lemma differentiableAt_turnedPower (α φ : ℝ) {κ : ℂ} (hκ : κ ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (turnedPower α φ) κ :=
  (((Complex.differentiableAt_log hκ).const_mul _).add_const _).cexp

/-- The quarter of the plane between the positive real axis and the negative imaginary axis. -/
lemma arg_mem_of_quadrant {κ : ℂ} (h1 : 0 ≤ κ.re) (h2 : κ.im ≤ 0) :
    κ.arg ∈ Set.Icc (-(Real.pi / 2)) 0 := by
  have h3 := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h1)).1
  refine ⟨h3, ?_⟩
  rcases h2.lt_or_eq with h4 | h4
  · exact (Complex.arg_neg_iff.2 h4).le
  · have h5 : κ = (κ.re : ℂ) := Complex.ext rfl (by simp [h4])
    rw [h5, Complex.arg_ofReal_of_nonneg h1]

/-- The cosines of the five powers in the comparison function. -/
lemma sector_cos {z : ℂ} (hz0 : z ≠ 0) (hzr : 0 ≤ z.re) (hzi : z.im ≤ 0) :
    (0 ≤ Real.cos (1 / 3 * z.arg + -(Real.pi / 3)) ∧
      Real.cos (1 / 3 * z.arg + -(Real.pi / 3)) ≤ z.re / ‖z‖) ∧
    1 / 2 ≤ Real.cos (1 / 3 * z.arg + 0) ∧ 1 / 2 ≤ Real.cos (-1 * z.arg + -(Real.pi / 4)) ∧
    1 / 4 ≤ Real.cos (-(3 / 2) * z.arg + -(3 * Real.pi / 8)) ∧
    1 / 4 ≤ Real.cos (3 / 2 * z.arg + 3 * Real.pi / 8) := by
  have hπ := Real.pi_pos
  have hc8 : 1 / 4 ≤ Real.cos (3 * Real.pi / 8) := by
    have h1 := Real.mul_le_sin (x := Real.pi / 8) (by positivity) (by linarith)
    have h2 : 2 / Real.pi * (Real.pi / 8) = 1 / 4 := by field_simp; norm_num
    rw [h2, ← Real.cos_pi_div_two_sub] at h1
    convert h1 using 2
    ring
  have hc : ∀ x, 0 ≤ x → x ≤ Real.pi / 3 → 1 / 2 ≤ Real.cos x := fun x h1 h2 => by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h1 (by linarith) h2
  obtain ⟨h1, h2⟩ := arg_mem_of_quadrant hzr hzi
  have hle : ∀ x y : ℝ, |x| ≤ y → y ≤ Real.pi → Real.cos y ≤ Real.cos x := fun x y hx hy => by
    rw [← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy hx
  refine ⟨⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩, ?_⟩,
    (hc (Real.pi / 6) (by positivity) (by linarith)).trans
      (hle _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)),
    (hc (Real.pi / 4) (by positivity) (by linarith)).trans
      (hle _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)),
    hc8.trans (hle _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)),
    hc8.trans (hle _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith))⟩
  -- `sin(s/3) ≤ s/3 ≤ sin s` for `s = π/2 + arg z`.
  set s := Real.pi / 2 + z.arg with hs
  have h3 : Real.cos (1 / 3 * z.arg + -(Real.pi / 3)) = Real.sin (s / 3) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg]
    congr 1
    rw [hs]
    ring
  have h4 : z.re / ‖z‖ = Real.sin s := by
    rw [hs, add_comm, Real.sin_add_pi_div_two, Complex.cos_arg hz0]
  have h5 : 0 ≤ s := by linarith
  have h6 := Real.sin_le (x := s / 3) (by linarith)
  have h7 := Real.mul_le_sin h5 (by linarith)
  have h8 : s / 3 ≤ 2 / Real.pi * s := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hπ]
    nlinarith [Real.pi_le_four]
  rw [h3, h4]
  linarith

/-- The comparison function: a combination of powers of `κ` with positive real parts. -/
def sectorMajorant (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) (z : ℂ) : ℂ :=
  a₁ * turnedPower (1 / 3) (-(Real.pi / 3)) z + a₂ * turnedPower (1 / 3) 0 z + a₃ +
    a₄ * turnedPower (-1) (-(Real.pi / 4)) z +
    a₅ * turnedPower (-(3 / 2)) (-(3 * Real.pi / 8)) z +
    a₆ * turnedPower (3 / 2) (3 * Real.pi / 8) z

lemma re_sectorMajorant (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (sectorMajorant a₁ a₂ a₃ a₄ a₅ a₆ z).re =
      a₁ * (‖z‖ ^ (1 / 3 : ℝ) * Real.cos (1 / 3 * z.arg + -(Real.pi / 3))) +
      a₂ * (‖z‖ ^ (1 / 3 : ℝ) * Real.cos (1 / 3 * z.arg + 0)) + a₃ +
      a₄ * (‖z‖ ^ (-1 : ℝ) * Real.cos (-1 * z.arg + -(Real.pi / 4))) +
      a₅ * (‖z‖ ^ (-(3 / 2) : ℝ) * Real.cos (-(3 / 2) * z.arg + -(3 * Real.pi / 8))) +
      a₆ * (‖z‖ ^ (3 / 2 : ℝ) * Real.cos (3 / 2 * z.arg + 3 * Real.pi / 8)) := by
  simp only [sectorMajorant, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    re_turnedPower _ _ hz]

lemma differentiableAt_sectorMajorant (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (sectorMajorant a₁ a₂ a₃ a₄ a₅ a₆) z := by
  have h1 := fun α φ => differentiableAt_turnedPower α φ hz
  exact ((((((h1 _ _).const_mul _).add ((h1 _ _).const_mul _)).add_const _).add
    ((h1 _ _).const_mul _)).add ((h1 _ _).const_mul _)).add ((h1 _ _).const_mul _)

/-- The bounds on the four pieces of the boundary lie below the comparison function. -/
lemma le_re_sectorMajorant {ε q₀ q₂ A₁ A₂ A₃ A₄ A₅ A₆ δ : ℝ} (hε : 0 < ε) (hq₀ : 0 < q₀)
    (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄) (h₅ : 0 ≤ A₅) (hδ : 0 < δ)
    (hq2 : 4 * A₆ / δ ≤ q₂ ^ (1 / 2 : ℝ)) {z : ℂ} (hz : q₀ ≤ ‖z‖) (hzi : z.im ≤ 0)
    (hzr : ε * ‖z‖ ≤ z.re) :
    (z.im = 0 → A₁ * ‖z‖ ^ (1 / 3 : ℝ) ≤ (sectorMajorant (2 * A₁) (2 * A₂) A₃ (2 * A₄)
      (4 * (A₅ * q₀ ^ (3 / 2 : ℝ))) δ z).re) ∧
    A₂ * ‖z‖ ^ (1 / 3 : ℝ) + A₃ + A₄ * ‖z‖ ^ (-1 : ℝ) ≤ (sectorMajorant (2 * A₁) (2 * A₂) A₃
      (2 * A₄) (4 * (A₅ * q₀ ^ (3 / 2 : ℝ))) δ z).re ∧
    (‖z‖ = q₀ → A₅ ≤ (sectorMajorant (2 * A₁) (2 * A₂) A₃ (2 * A₄)
      (4 * (A₅ * q₀ ^ (3 / 2 : ℝ))) δ z).re) ∧
    (‖z‖ = q₂ → A₆ * ‖z‖ ≤ (sectorMajorant (2 * A₁) (2 * A₂) A₃ (2 * A₄)
      (4 * (A₅ * q₀ ^ (3 / 2 : ℝ))) δ z).re) := by
  have hzn : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzn
  have hzr0 : 0 ≤ z.re := (by positivity : 0 ≤ ε * ‖z‖).trans hzr
  obtain ⟨⟨t1, -⟩, t2, t4, t5, t6⟩ := sector_cos hz0 hzr0 hzi
  rw [re_sectorMajorant _ _ _ _ _ _ hz0]
  have key : ∀ a p c b : ℝ, 0 ≤ a → 0 ≤ p → 0 < b → 1 / b ≤ c → a * p ≤ b * a * (p * c) := by
    intro a p c b ha hp hb hc
    calc a * p = b * a * (p * (1 / b)) := by field_simp
      _ ≤ _ := by gcongr
  have p1 := Real.rpow_nonneg hzn.le (1 / 3 : ℝ)
  have p2 := Real.rpow_nonneg hzn.le (-1 : ℝ)
  have p3 := Real.rpow_nonneg hzn.le (-(3 / 2) : ℝ)
  have p4 := Real.rpow_nonneg hzn.le (3 / 2 : ℝ)
  have p5 := mul_nonneg h₅ (Real.rpow_nonneg hq₀.le (3 / 2 : ℝ))
  have n1 : 0 ≤ 2 * A₁ * (‖z‖ ^ (1 / 3 : ℝ) * Real.cos (1 / 3 * z.arg + -(Real.pi / 3))) :=
    mul_nonneg (by linarith) (mul_nonneg p1 t1)
  have n2 := key A₂ _ _ 2 h₂ p1 two_pos t2
  have n4 := key A₄ _ _ 2 h₄ p2 two_pos t4
  have n5 := key _ _ _ 4 p5 p3 four_pos t5
  have n6 : δ / 4 * ‖z‖ ^ (3 / 2 : ℝ) ≤
      δ * (‖z‖ ^ (3 / 2 : ℝ) * Real.cos (3 / 2 * z.arg + 3 * Real.pi / 8)) := by
    refine (key (δ / 4) _ _ 4 (by linarith) p4 four_pos t6).trans_eq ?_
    ring
  have m2 := mul_nonneg h₂ p1
  have m4 := mul_nonneg h₄ p2
  have m5 := mul_nonneg p5 p3
  have m6 : 0 ≤ δ / 4 * ‖z‖ ^ (3 / 2 : ℝ) := mul_nonneg (by linarith) p4
  refine ⟨fun h1 => ?_, by linarith, fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : z.arg = 0 := by
      have h3 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h1])
      rw [h3, Complex.arg_ofReal_of_nonneg hzr0]
    have h3 : Real.cos (1 / 3 * z.arg + -(Real.pi / 3)) = 1 / 2 := by
      rw [h2, mul_zero, zero_add, Real.cos_neg, Real.cos_pi_div_three]
    rw [h3]
    linarith
  · have h2 : A₅ * q₀ ^ (3 / 2 : ℝ) * ‖z‖ ^ (-(3 / 2) : ℝ) = A₅ := by
      rw [h1, mul_assoc, ← Real.rpow_add hq₀]
      norm_num
    linarith
  · have h2 : A₆ * ‖z‖ ≤ δ / 4 * ‖z‖ ^ (3 / 2 : ℝ) := by
      have h3 : ‖z‖ ^ (3 / 2 : ℝ) = ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ := by
        rw [← Real.rpow_add_one hzn.ne']
        norm_num
      rw [h3, h1, ← mul_assoc]
      rw [h1] at hzn
      refine mul_le_mul_of_nonneg_right ?_ hzn.le
      rw [div_le_iff₀ hδ] at hq2
      linarith
    linarith

/-- **Comparison in a sector.** The bounds are `exp(A₁ |κ|^(1/3))` on the real axis,
`exp(A₂ |κ|^(1/3) + A₃ + A₄ / |κ|)` on the ray `Re κ = ε |κ|` and `exp A₅` on the arc `|κ| = q₀`. -/
theorem norm_le_of_sector {h : ℂ → ℂ} {ε q₀ A₁ A₂ A₃ A₄ A₅ A₆ : ℝ} (hε : 0 < ε) (hq₀ : 0 < q₀)
    (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄) (h₅ : 0 ≤ A₅)
    (hd : ∀ κ : ℂ, q₀ ≤ ‖κ‖ → κ.im ≤ 0 → ε * ‖κ‖ ≤ κ.re → DifferentiableAt ℂ h κ)
    (hb₁ : ∀ κ : ℂ, q₀ ≤ ‖κ‖ → κ.im = 0 → ε * ‖κ‖ ≤ κ.re →
      ‖h κ‖ ≤ Real.exp (A₁ * ‖κ‖ ^ (1 / 3 : ℝ)))
    (hb₂ : ∀ κ : ℂ, q₀ ≤ ‖κ‖ → κ.im ≤ 0 → ε * ‖κ‖ = κ.re →
      ‖h κ‖ ≤ Real.exp (A₂ * ‖κ‖ ^ (1 / 3 : ℝ) + A₃ + A₄ * ‖κ‖ ^ (-1 : ℝ)))
    (hb₃ : ∀ κ : ℂ, ‖κ‖ = q₀ → κ.im ≤ 0 → ε * ‖κ‖ ≤ κ.re → ‖h κ‖ ≤ Real.exp A₅)
    (hb₄ : ∀ κ : ℂ, q₀ ≤ ‖κ‖ → κ.im ≤ 0 → ε * ‖κ‖ ≤ κ.re → ‖h κ‖ ≤ Real.exp (A₆ * ‖κ‖))
    {κ : ℂ} (hκ : q₀ ≤ ‖κ‖) (hκi : κ.im ≤ 0) (hκr : ε * ‖κ‖ ≤ κ.re) :
    ‖h κ‖ ≤ Real.exp (2 * A₁ * (κ.re / ‖κ‖) * ‖κ‖ ^ (1 / 3 : ℝ) + 2 * A₂ * ‖κ‖ ^ (1 / 3 : ℝ) + A₃ +
      2 * A₄ * ‖κ‖ ^ (-1 : ℝ) + 4 * A₅ * (‖κ‖ / q₀) ^ (-(3 / 2) : ℝ)) := by
  -- The comparison function, with a small multiple `δ` of the last power.
  set M : ℝ → ℂ → ℂ := fun δ => sectorMajorant (2 * A₁) (2 * A₂) A₃ (2 * A₄)
    (4 * (A₅ * q₀ ^ (3 / 2 : ℝ))) δ with hM
  have hslit : ∀ z : ℂ, q₀ ≤ ‖z‖ → ε * ‖z‖ ≤ z.re → z ∈ Complex.slitPlane := fun z hz hzr =>
    Complex.mem_slitPlane_iff.2 (.inl ((mul_pos hε (hq₀.trans_le hz)).trans_le hzr))
  -- The comparison for each `δ > 0`.
  have hcomp : ∀ δ > 0, ‖h κ * Complex.exp (-M δ κ)‖ ≤ 1 := by
    intro δ hδ
    obtain ⟨Q, hQ⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (y := 1 / 2)
      (by norm_num)).eventually_ge_atTop (4 * A₆ / δ))
    set q₂ := max Q (‖κ‖ + 1) with hq₂
    have hκ2 : ‖κ‖ < q₂ := by linarith [le_max_right Q (‖κ‖ + 1)]
    have hbd : ∀ z : ℂ, q₀ ≤ ‖z‖ → z.im ≤ 0 → ε * ‖z‖ ≤ z.re →
        (z.im = 0 ∨ ε * ‖z‖ = z.re ∨ ‖z‖ = q₀ ∨ ‖z‖ = q₂) → ‖h z * Complex.exp (-M δ z)‖ ≤ 1 := by
      intro z hz hzi hzr hor
      obtain ⟨b1, b2, b3, b4⟩ := le_re_sectorMajorant hε hq₀ h₁ h₂ h₃ h₄ h₅ hδ
        (hQ q₂ (le_max_left _ _)) hz hzi hzr
      have hle : ∀ a : ℝ, ‖h z‖ ≤ Real.exp a → a ≤ (M δ z).re →
          ‖h z * Complex.exp (-M δ z)‖ ≤ 1 := by
        intro a h1 h2
        rw [norm_mul, Complex.norm_exp, Complex.neg_re]
        calc ‖h z‖ * Real.exp (-(M δ z).re) ≤ Real.exp a * Real.exp (-(M δ z).re) := by gcongr
          _ = Real.exp (a - (M δ z).re) := by rw [← Real.exp_add, sub_eq_add_neg]
          _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rcases hor with h1 | h1 | h1 | h1
      · exact hle _ (hb₁ z hz h1 hzr) (b1 h1)
      · exact hle _ (hb₂ z hz hzi h1) b2
      · exact hle _ (hb₃ z h1 hzi hzr) (b3 h1)
      · exact hle _ (hb₄ z hz hzi hzr) (b4 h1)
    by_cases hor : κ.im = 0 ∨ ε * ‖κ‖ = κ.re ∨ ‖κ‖ = q₀ ∨ ‖κ‖ = q₂
    · exact hbd κ hκ hκi hκr hor
    push Not at hor
    set U : Set ℂ := {z | q₀ < ‖z‖ ∧ ‖z‖ < q₂ ∧ z.im < 0 ∧ ε * ‖z‖ < z.re} with hU
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt Complex.continuous_im continuous_const).inter
          (isOpen_lt (continuous_const.mul continuous_norm) Complex.continuous_re)))
    have hUc : closure U ⊆ {z | q₀ ≤ ‖z‖ ∧ ‖z‖ ≤ q₂ ∧ z.im ≤ 0 ∧ ε * ‖z‖ ≤ z.re} :=
      closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          ((isClosed_le continuous_norm continuous_const).inter
            ((isClosed_le Complex.continuous_im continuous_const).inter
              (isClosed_le (continuous_const.mul continuous_norm) Complex.continuous_re))))
    have hUb : Bornology.IsBounded U := (Metric.isBounded_ball (x := (0 : ℂ)) (r := q₂)).subset
      fun z hz => by simpa using hz.2.1
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => h z * Complex.exp (-M δ z))
      hUb (DifferentiableOn.diffContOnCl fun z hz => ?_) (fun z hz => ?_)
      (subset_closure (show κ ∈ U from ⟨lt_of_le_of_ne hκ (Ne.symm hor.2.2.1), hκ2,
        lt_of_le_of_ne hκi hor.1, lt_of_le_of_ne hκr hor.2.1⟩))
    · obtain ⟨h1, -, h3, h4⟩ := hUc hz
      exact ((hd z h1 h3 h4).mul (differentiableAt_sectorMajorant _ _ _ _ _ _
        (hslit z h1 h4)).neg.cexp).differentiableWithinAt
    · obtain ⟨h1, h2, h3, h4⟩ := hUc hz.1
      refine hbd z h1 h3 h4 ?_
      by_contra! h5
      refine hz.2 ?_
      rw [hUo.interior_eq]
      exact ⟨lt_of_le_of_ne h1 (Ne.symm h5.2.2.1), lt_of_le_of_ne h2 h5.2.2.2,
        lt_of_le_of_ne h3 h5.1, lt_of_le_of_ne h4 h5.2.1⟩
  -- The limit `δ → 0`.
  have hκn : 0 < ‖κ‖ := by linarith
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hκn
  have hlim : ‖h κ‖ ≤ Real.exp (M 0 κ).re := by
    have h1 : Tendsto (fun δ : ℝ => Real.exp (M δ κ).re) (𝓝[>] 0) (𝓝 (Real.exp (M 0 κ).re)) := by
      refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
      simp only [hM, sectorMajorant]
      fun_prop
    refine ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun δ hδ => ?_)
    have h2 := hcomp δ hδ
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)] at h2
    exact h2
  refine hlim.trans (Real.exp_le_exp.2 ?_)
  obtain ⟨⟨-, t1⟩, -, -, -, -⟩ := sector_cos hκ0
    ((by positivity : 0 ≤ ε * ‖κ‖).trans hκr) hκi
  rw [hM, re_sectorMajorant _ _ _ _ _ _ hκ0, zero_mul, add_zero]
  have p1 := Real.rpow_nonneg hκn.le (1 / 3 : ℝ)
  have p2 := Real.rpow_nonneg hκn.le (-1 : ℝ)
  have p3 := Real.rpow_nonneg hκn.le (-(3 / 2) : ℝ)
  have p5 := mul_nonneg h₅ (Real.rpow_nonneg hq₀.le (3 / 2 : ℝ))
  have h6 : 4 * A₅ * (‖κ‖ / q₀) ^ (-(3 / 2) : ℝ) =
      4 * (A₅ * q₀ ^ (3 / 2 : ℝ)) * ‖κ‖ ^ (-(3 / 2) : ℝ) := by
    rw [Real.div_rpow hκn.le hq₀.le, Real.rpow_neg hq₀.le, div_inv_eq_mul]
    ring
  rw [h6]
  have key : ∀ a p c : ℝ, 0 ≤ a → 0 ≤ p → c ≤ 1 → a * (p * c) ≤ a * p := fun a p c ha hp hc =>
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp hc) ha
  have q1 : 2 * A₁ * (‖κ‖ ^ (1 / 3 : ℝ) * Real.cos (1 / 3 * κ.arg + -(Real.pi / 3))) ≤
      2 * A₁ * (κ.re / ‖κ‖) * ‖κ‖ ^ (1 / 3 : ℝ) := by
    calc _ ≤ 2 * A₁ * (‖κ‖ ^ (1 / 3 : ℝ) * (κ.re / ‖κ‖)) := by gcongr
      _ = _ := by ring
  exact add_le_add (add_le_add (add_le_add (add_le_add q1
    (key _ _ _ (by linarith) p1 (Real.cos_le_one _))) le_rfl)
    (key _ _ _ (by linarith) p2 (Real.cos_le_one _)))
    (key _ _ _ (by linarith) p3 (Real.cos_le_one _))

/-- The comparison in the sector `Re κ ≥ ε |κ|` on both sides of the real axis. -/
theorem norm_le_of_two_sectors {h : ℂ → ℂ} {ε q₀ A₁ A₂ A₃ A₄ A₅ A₆ : ℝ} (hε : 0 < ε)
    (hq₀ : 0 < q₀) (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄) (h₅ : 0 ≤ A₅)
    (hd : ∀ κ : ℂ, q₀ ≤ ‖κ‖ → ε * ‖κ‖ ≤ κ.re → DifferentiableAt ℂ h κ)
    (hb₁ : ∀ κ : ℂ, q₀ ≤ ‖κ‖ → κ.im = 0 → ε * ‖κ‖ ≤ κ.re →
      ‖h κ‖ ≤ Real.exp (A₁ * ‖κ‖ ^ (1 / 3 : ℝ)))
    (hb₂ : ∀ κ : ℂ, q₀ ≤ ‖κ‖ → ε * ‖κ‖ = κ.re →
      ‖h κ‖ ≤ Real.exp (A₂ * ‖κ‖ ^ (1 / 3 : ℝ) + A₃ + A₄ * ‖κ‖ ^ (-1 : ℝ)))
    (hb₃ : ∀ κ : ℂ, ‖κ‖ = q₀ → ε * ‖κ‖ ≤ κ.re → ‖h κ‖ ≤ Real.exp A₅)
    (hb₄ : ∀ κ : ℂ, q₀ ≤ ‖κ‖ → ε * ‖κ‖ ≤ κ.re → ‖h κ‖ ≤ Real.exp (A₆ * ‖κ‖))
    {κ : ℂ} (hκ : q₀ ≤ ‖κ‖) (hκr : ε * ‖κ‖ ≤ κ.re) :
    ‖h κ‖ ≤ Real.exp (2 * A₁ * (κ.re / ‖κ‖) * ‖κ‖ ^ (1 / 3 : ℝ) + 2 * A₂ * ‖κ‖ ^ (1 / 3 : ℝ) + A₃ +
      2 * A₄ * ‖κ‖ ^ (-1 : ℝ) + 4 * A₅ * (‖κ‖ / q₀) ^ (-(3 / 2) : ℝ)) := by
  rcases le_total κ.im 0 with hi | hi
  · exact norm_le_of_sector hε hq₀ h₁ h₂ h₃ h₄ h₅ (fun z h1 _ h3 => hd z h1 h3) hb₁
      (fun z h1 _ h3 => hb₂ z h1 h3) (fun z h1 _ h3 => hb₃ z h1 h3)
      (fun z h1 _ h3 => hb₄ z h1 h3) hκ hi hκr
  · have hn : ∀ z : ℂ, ‖starRingEnd ℂ z‖ = ‖z‖ := Complex.norm_conj
    have h1 := norm_le_of_sector (h := fun z => starRingEnd ℂ (h (starRingEnd ℂ z)))
      (κ := starRingEnd ℂ κ) (A₆ := A₆) hε hq₀ h₁ h₂ h₃ h₄ h₅
      (fun z h1 _ h3 => ?_) (fun z h1 h2 h3 => ?_) (fun z h1 _ h3 => ?_) (fun z h1 _ h3 => ?_)
      (fun z h1 _ h3 => ?_) (by rwa [hn]) (by simpa using hi) (by rwa [hn, Complex.conj_re])
    · simpa only [hn, Complex.conj_conj, Complex.conj_re] using h1
    · have h4 := hd (starRingEnd ℂ z) (by rwa [hn]) (by rwa [hn, Complex.conj_re])
      exact differentiableAt_conj_conj_iff.2 h4
    · rw [hn, ← hn z]
      exact hb₁ _ (by rwa [hn]) (by simpa using h2) (by rwa [hn, Complex.conj_re])
    · rw [hn, ← hn z]
      exact hb₂ _ (by rwa [hn]) (by rwa [hn, Complex.conj_re])
    · rw [hn]
      exact hb₃ _ (by rwa [hn]) (by rwa [hn, Complex.conj_re])
    · rw [hn, ← hn z]
      exact hb₄ _ (by rwa [hn]) (by rwa [hn, Complex.conj_re])

end MolecularGround
