module

public import Mathlib

/-!
# The errors of the weighted estimate

An inequality between real numbers: with a suitable choice of the parameters the errors of the
weighted estimate are at most half of the gain from the weight.
-/

@[expose] public section

namespace MolecularGround

variable {D γ C L a ϑ q K m r s l η g F B Q : ℝ}

section Errors

variable (hγ : 0 ≤ γ) (hD : 0 < D) (hϑ : 0 < ϑ) (hq : 1 ≤ q) (hr0 : 0 < r) (hs0 : 0 < s)

include hq hr0 hs0

omit hq in
private lemma one_div_sq_le (hs1 : r ≤ 2 * (q * s)) : 1 / s ^ 2 ≤ 4 * q ^ 2 / r ^ 2 := by
  have hsi : 1 / s ≤ 2 * q / r := by
    rw [div_le_div_iff₀ hs0 hr0]
    linarith
  calc 1 / s ^ 2 = (1 / s) ^ 2 := by rw [one_div_pow]
    _ ≤ (2 * q / r) ^ 2 := by gcongr
    _ = _ := by ring

include hϑ

/-- The error from the gradient of the leading exponent. -/
private lemma error_exponent_le (hK : 0 < K) (h1 : 48000 * γ ^ 2 ≤ D * m * K)
    (hs1 : r ≤ 2 * (q * s)) (hl : 0 ≤ l) (hl2 : (1 + l) ^ 2 * (K * q ^ 3) ≤ 4 * r)
    (hF : F ≤ (1 + l) ^ 2 / s ^ 2 + r ^ 2 * l ^ 2 / s ^ 4) :
    60 * γ ^ 2 * ϑ * F ≤ D / 10 * (m * (ϑ * q / r)) := by
  have hq0 : 0 < q := by linarith
  have hsi2 := one_div_sq_le hr0 hs0 hs1
  have e1 : F ≤ 80 * q / (K * r) := by
    refine hF.trans ?_
    have e2 : (1 + l) ^ 2 / s ^ 2 ≤ (1 + l) ^ 2 * (4 * q ^ 4 / r ^ 2) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (hsi2.trans ?_) (sq_nonneg _)
      have := pow_le_pow_right₀ hq (show 2 ≤ 4 by norm_num)
      gcongr
    have e3 : r ^ 2 * l ^ 2 / s ^ 4 ≤ (1 + l) ^ 2 * (16 * q ^ 4 / r ^ 2) := by
      calc r ^ 2 * l ^ 2 / s ^ 4 = r ^ 2 * l ^ 2 * (1 / s ^ 2) ^ 2 := by field_simp
        _ ≤ r ^ 2 * (1 + l) ^ 2 * (4 * q ^ 2 / r ^ 2) ^ 2 := by
            gcongr
            linarith
        _ = _ := by field_simp; ring
    calc _ ≤ (1 + l) ^ 2 * (20 * q ^ 4 / r ^ 2) := by
          refine (add_le_add e2 e3).trans_eq ?_
          ring
      _ = (1 + l) ^ 2 * (K * q ^ 3) * (20 * q / (K * r ^ 2)) := by field_simp
      _ ≤ 4 * r * (20 * q / (K * r ^ 2)) := by gcongr
      _ = _ := by field_simp; ring
  calc _ ≤ 60 * γ ^ 2 * ϑ * (80 * q / (K * r)) := by gcongr
    _ = 48000 * γ ^ 2 * ((ϑ * q / r) / (10 * K)) := by field_simp; ring
    _ ≤ D * m * K * ((ϑ * q / r) / (10 * K)) := by gcongr
    _ = _ := by field_simp

include hD

omit hs0 in
/-- The error from the gradient of the weight. -/
private lemma error_weight_le (ha : 0 ≤ a) (ha1 : a * (192 + 3072 * L ^ 2) ≤ D) (hK : 1 ≤ K)
    (hm : 0 < m) (h2 : 240 * m ≤ D * K) (hr : K * q ^ 3 ≤ r) (hg : η ^ 2 ≤ g) (hg2 : g ≤ 2)
    (hB : B ≤ 2 * (m * ϑ * q / r + 2 * (a * ϑ / q ^ 2) * g) ^ 2 +
      2 * (16 * (a * ϑ / q ^ 2) * η * L * q) ^ 2) :
    6 * B / ϑ ≤ D / 10 * (m * (ϑ * q / r)) + D * (a * ϑ / q ^ 2) * g := by
  have hq0 : 0 < q := by linarith
  have hK0 : 0 < K := by linarith
  have hg0 : 0 ≤ g := (sq_nonneg η).trans hg
  have hmu : m * ϑ * q / r = m * (ϑ * q / r) := by ring
  rw [hmu] at hB
  set u := ϑ * q / r with hu
  have hu0 : 0 < u := by positivity
  set κ := a * ϑ / q ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have e1 : 6 * B / ϑ ≤ 24 * (m * u) * (m * q / r) + 192 * κ * g * (a / q ^ 2) +
      3072 * κ * g * L ^ 2 * a := by
    have e2 : B ≤ 4 * (m * u) ^ 2 + 16 * κ ^ 2 * (2 * g) + 512 * κ ^ 2 * g * L ^ 2 * q ^ 2 := by
      refine hB.trans ?_
      have e3 : (m * u + 2 * κ * g) ^ 2 ≤ 2 * (m * u) ^ 2 + 2 * (2 * κ * g) ^ 2 :=
        (add_sq_le).trans_eq (mul_add _ _ _)
      have e4 : g ^ 2 ≤ 2 * g := by rw [sq]; gcongr
      have e5 : (2 * κ * g) ^ 2 ≤ 4 * κ ^ 2 * (2 * g) := by
        calc _ = 4 * κ ^ 2 * g ^ 2 := by ring
          _ ≤ _ := by gcongr
      have e6 : (16 * κ * η * L * q) ^ 2 ≤ 256 * κ ^ 2 * g * L ^ 2 * q ^ 2 := by
        calc _ = 256 * κ ^ 2 * η ^ 2 * L ^ 2 * q ^ 2 := by ring
          _ ≤ _ := by gcongr
      have e7 : 16 * κ ^ 2 * (2 * g) = 4 * (4 * κ ^ 2 * (2 * g)) := by ring
      linarith
    calc _ ≤ 6 * (4 * (m * u) ^ 2 + 16 * κ ^ 2 * (2 * g) +
          512 * κ ^ 2 * g * L ^ 2 * q ^ 2) / ϑ := by gcongr
      _ = _ := by
          rw [hu, hκ]
          field_simp
          ring
  have e2 : 24 * (m * u) * (m * q / r) ≤ D / 10 * (m * u) := by
    have e3 : 24 * (m * q / r) ≤ D / 10 := by
      rw [mul_div_assoc', div_le_iff₀ hr0]
      have e4 : 240 * m * q ≤ D * K * q := by gcongr
      have e5 : D * (K * q) ≤ D * r := by
        gcongr
        refine le_trans ?_ hr
        gcongr
        exact le_self_pow₀ hq (by norm_num)
      linarith
    calc _ = 24 * (m * q / r) * (m * u) := by ring
      _ ≤ _ := by gcongr
  have e3 : 192 * κ * g * (a / q ^ 2) + 3072 * κ * g * L ^ 2 * a ≤ D * κ * g := by
    have e4 : a / q ^ 2 ≤ a := div_le_self ha (one_le_pow₀ hq)
    calc _ ≤ 192 * κ * g * a + 3072 * κ * g * L ^ 2 * a := by gcongr
      _ = a * (192 + 3072 * L ^ 2) * (κ * g) := by ring
      _ ≤ D * (κ * g) := by gcongr
      _ = _ := by ring
  linarith

include hr0 in
/-- The error from the gradient of the angle. -/
private lemma error_angle_le (hm : 0 < m) (h3 : 1600 ≤ D * m * (ϑ ^ 2 * q)) (hqr : q ≤ r)
    (hs2 : q * s ≤ 2 * r) (hQ : Q ≤ 8 * s ^ 2 / r ^ 4) :
    5 * Q / ϑ ≤ D / 10 * (m * (ϑ * q / r)) := by
  have hq0 : 0 < q := by linarith
  have hs3 : s ≤ 2 * r / q := by
    rw [le_div_iff₀ hq0]
    linarith
  have hv : ϑ ^ 2 * q ≤ ϑ ^ 2 * q * (q ^ 2 * r) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq)
      (hq.trans hqr))
  have e1 : Q ≤ 32 / (q ^ 2 * r ^ 2) := by
    refine hQ.trans ?_
    calc 8 * s ^ 2 / r ^ 4 ≤ 8 * (2 * r / q) ^ 2 / r ^ 4 := by gcongr
      _ = _ := by field_simp; ring
  calc _ ≤ 5 * (32 / (q ^ 2 * r ^ 2)) / ϑ := by gcongr
    _ = 1600 * (1 / (10 * q ^ 2 * r ^ 2 * ϑ)) := by field_simp; ring
    _ ≤ D * m * (ϑ ^ 2 * q * (q ^ 2 * r)) * (1 / (10 * q ^ 2 * r ^ 2 * ϑ)) := by
        gcongr
        have : D * m * (ϑ ^ 2 * q) ≤ D * m * (ϑ ^ 2 * q * (q ^ 2 * r)) := by gcongr
        linarith
    _ = _ := by field_simp

/-- The error from the potential. -/
private lemma error_potential_le (hϑ1 : ϑ ≤ 1) (hC : 0 ≤ C) (hm : 0 < m)
    (h3 : 240 * C ≤ D * m * (ϑ ^ 2 * q)) (hq3 : q ^ 3 ≤ r) (hs1 : r ≤ 2 * (q * s)) :
    3 * (C * (1 / (ϑ * r) + 1 / s ^ 2)) ≤ D / 10 * (m * (ϑ * q / r)) := by
  have hq0 : 0 < q := by linarith
  have hsi2 := one_div_sq_le hr0 hs0 hs1
  have e1 : 3 * (C * (1 / (ϑ * r))) ≤ D / 20 * (m * (ϑ * q / r)) := by
    calc _ = 60 * C * (1 / (20 * ϑ * r)) := by field_simp; ring
      _ ≤ D * m * (ϑ ^ 2 * q) * (1 / (20 * ϑ * r)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  have e2 : 3 * (C * (1 / s ^ 2)) ≤ D / 20 * (m * (ϑ * q / r)) := by
    calc _ ≤ 3 * (C * (4 * q ^ 2 / r ^ 2)) := by gcongr
      _ = 240 * C * (q ^ 2 / (20 * r ^ 2)) := by ring
      _ ≤ D * m * (ϑ ^ 2 * q) * (q ^ 2 / (20 * r ^ 2)) := by gcongr
      _ = D * m * ϑ / (20 * r ^ 2) * (ϑ * q ^ 3) := by ring
      _ ≤ D * m * ϑ / (20 * r ^ 2) * (1 * r * q) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ϑ * q ^ 3 ≤ 1 * r := by gcongr
            _ ≤ 1 * r * q := le_mul_of_one_le_right (by positivity) hq
      _ = _ := by field_simp
  rw [mul_add, mul_add]
  linarith

include hγ in
/-- The error from the difference of the angle and its limit. -/
private lemma error_limit_le (hϑ1 : ϑ ≤ 1) (hm : 0 < m)
    (h3 : 160 * γ * D ≤ D * m * (ϑ ^ 2 * q)) (hs1 : r ≤ 2 * (q * s)) :
    2 * γ * D * (1 / s) * (4 / q ^ 2) ≤ D / 10 * (m * (ϑ * q / r)) := by
  have hq0 : 0 < q := by linarith
  have hsi : 1 / s ≤ 2 * q / r := by
    rw [div_le_div_iff₀ hs0 hr0]
    linarith
  calc _ ≤ 2 * γ * D * (2 * q / r) * (4 / q ^ 2) := by gcongr
    _ = 160 * γ * D * (1 / (10 * q * r)) := by field_simp; ring
    _ ≤ D * m * (ϑ ^ 2 * q) * (1 / (10 * q * r)) := by gcongr
    _ = D / 10 * (m * (ϑ ^ 2 / r)) := by field_simp
    _ ≤ _ := by
        gcongr
        nlinarith

end Errors

lemma fast_errors_le (hD : 0 < D) (hγ : 0 ≤ γ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha1 : a * (192 + 3072 * L ^ 2) ≤ D) (hϑ : 0 < ϑ)
    (hϑ1 : ϑ ≤ 1) (hq : 1 ≤ q) (hK : 1 ≤ K) (hm : 0 < m) (h1 : 48000 * γ ^ 2 ≤ D * m * K)
    (h2 : 240 * m ≤ D * K) (h3 : 1600 + 240 * C + 160 * γ * D ≤ D * m * (ϑ ^ 2 * q))
    (hr : K * q ^ 3 ≤ r) (hs1 : r ≤ 2 * (q * s)) (hs2 : q * s ≤ 2 * r) (hl : 0 ≤ l)
    (hl2 : (1 + l) ^ 2 * (K * q ^ 3) ≤ 4 * r) (hg : η ^ 2 ≤ g) (hg2 : g ≤ 2)
    (hF : F ≤ (1 + l) ^ 2 / s ^ 2 + r ^ 2 * l ^ 2 / s ^ 4)
    (hB : B ≤ 2 * (m * ϑ * q / r + 2 * (a * ϑ / q ^ 2) * g) ^ 2 +
      2 * (16 * (a * ϑ / q ^ 2) * η * L * q) ^ 2)
    (hQ : Q ≤ 8 * s ^ 2 / r ^ 4) :
    60 * γ ^ 2 * ϑ * F + 6 * B / ϑ + 5 * Q / ϑ + 3 * (C * (1 / (ϑ * r) + 1 / s ^ 2)) +
      2 * γ * D * (1 / s) * (4 / q ^ 2) ≤
        D / 2 * (m * ϑ * q / r + 2 * (a * ϑ / q ^ 2) * g) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hs0 : 0 < s := by
    by_contra h
    have : q * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0.le (not_lt.1 h)
    linarith
  have hq3 : q ^ 3 ≤ r := (le_mul_of_one_le_left (by positivity) hK).trans hr
  have hqr : q ≤ r := (le_self_pow₀ hq (by norm_num)).trans hq3
  have hγD : 0 ≤ γ * D := by positivity
  have t1 := error_exponent_le hϑ hq hr0 hs0 (by linarith) h1 hs1 hl hl2 hF
  have t2 := error_weight_le hD hϑ hq hr0 ha ha1 hK hm h2 hr hg hg2 hB
  have t3 := error_angle_le hD hϑ hq hr0 hs0 hm (by linarith) hqr hs2 hQ
  have t4 := error_potential_le hD hϑ hq hr0 hs0 hϑ1 hC hm (by linarith) hq3 hs1
  have t5 := error_limit_le hγ hD hϑ hq hr0 hs0 hϑ1 hm (by linarith) hs1
  have hmu : m * ϑ * q / r = m * (ϑ * q / r) := by ring
  rw [hmu]
  linarith

end MolecularGround
