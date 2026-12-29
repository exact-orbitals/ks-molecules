module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Analysis.Orders

/-! Fixed-mixture inverse-square rate from the projected near and far estimates. -/

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- At fixed geometry the exponential spectator weight beats every
polynomial bound on the far carrier, with constants fixed before radius. -/
theorem exponential_source_with_polynomial_growth {κ A B : ℝ} (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ r ≥ 1, A / r ^ 2 + B * (Real.exp (-(κ * (r / 2))) * r ^ k) ≤ C / r ^ 2 := by
  obtain ⟨C, hC, hPow⟩ := exists_pow_le_exp (k + 2) (half_pos hκ)
  refine ⟨A + B * C, by positivity, fun r hr => ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hP := hPow r hr₀.le
  rw [pow_add, show κ / 2 * r = κ * (r / 2) by ring] at hP
  have hExp : Real.exp (-(κ * (r / 2))) * Real.exp (κ * (r / 2)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hBound : Real.exp (-(κ * (r / 2))) * r ^ k ≤ C / r ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < r ^ 2)).2
    calc
      _ = Real.exp (-(κ * (r / 2))) * (r ^ k * r ^ 2) := by ring
      _ ≤ Real.exp (-(κ * (r / 2))) * (C * Real.exp (κ * (r / 2))) :=
        mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
      _ = C := by rw [mul_left_comm, hExp, mul_one]
  calc
    _ ≤ A / r ^ 2 + B * (C / r ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hBound hB)
    _ = _ := by ring

/-- The quantitative projected source rate follows from bounded normalized
fiber mass and at-most-polynomial spectator Hardy norm. The exact same
source function is used in the input bound and conclusion. -/
theorem projected_source_inverseSquare {ι : Type*} {r N H : ι → ℝ} {s : ι → ℂ}
    {κ M T B P : ℝ} {k : ℕ} (hκ : 0 < κ) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hNear : ∀ x, 1 ≤ r x → N x ≤ B)
    (hFar : ∀ x, 1 ≤ r x → H x ≤ P * r x ^ k)
    (hSource : ∀ x, 1 ≤ r x → ‖s x‖ ≤
      2 / r x ^ 2 * M * N x + Real.exp (-(κ * (r x / 2))) * T * H x) :
    ∃ C ≥ 0, ∀ x, 1 ≤ r x → ‖s x‖ ≤ C / r x ^ 2 := by
  obtain ⟨C, hC, hR⟩ := exponential_source_with_polynomial_growth hκ
    (show 0 ≤ 2 * M * B by positivity) (show 0 ≤ T * P by positivity) k
  refine ⟨C, hC, fun x hx => (hSource x hx).trans ?_⟩
  calc
    _ ≤ 2 / r x ^ 2 * M * B + Real.exp (-(κ * (r x / 2))) * T * (P * r x ^ k) :=
      add_le_add (mul_le_mul_of_nonneg_left (hNear x hx) (by positivity))
        (mul_le_mul_of_nonneg_left (hFar x hx) (by positivity))
    _ = (2 * M * B) / r x ^ 2 +
        (T * P) * (Real.exp (-(κ * (r x / 2))) * r x ^ k) := by ring
    _ ≤ _ := hR _ hx

end MolecularGround.Fractional.ReciprocalCrossing
