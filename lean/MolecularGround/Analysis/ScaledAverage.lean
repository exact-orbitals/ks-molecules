module

public import MolecularGround.Analysis.Slices

/-!
# Averages on a small scale

A function with a small gradient in the electrons that leave is close to its averages against a
test function `ζ` with a small support. If all the averages are small, then the function is small
(`Division.integral_sq_le_of_averages`).
-/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- **A function with small averages and a small gradient.** -/
theorem Division.integral_sq_le_of_averages (e : Division n m q) {ζ : Config m → ℝ}
    (hζ : IsTest ζ) (h0 : ∀ z, 0 ≤ ζ z) (h1 : ∫ z, ζ z = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : ∀ z, ζ z ≠ 0 → ‖z‖ ≤ ρ) {u : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : HasH1Gradient u g) {r S : ℝ} (hr : 0 ≤ r) (hur : ∀ x, u x ≠ 0 → ‖e.leaving x‖ ≤ r)
    (hS : ∀ a, ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2 ≤ S) :
    ∫ x, ‖u x‖ ^ 2 ≤ 2 * ((r + ρ) ^ (m * 3) * volume.real (Metric.ball (0 : Config m) 1) * S) +
      2 * (Fintype.card (Fin n × Fin 3) * ρ ^ 2) *
        ∑ p : Fin m × Fin 3, ∫ x, ‖g (e (.inl p.1), p.2) x‖ ^ 2 := by
  have hζi := hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact (μ := volume)
  -- The averages.
  have i1 := (e.integral_average_translate hζ h.memLp).1
  have h6 : ∫ a, ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2 ≤
      (r + ρ) ^ (m * 3) * volume.real (Metric.ball (0 : Config m) 1) * S := by
    have h7 : ∀ a ∉ Metric.closedBall (0 : Config m) (r + ρ),
        ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2 = 0 := fun a ha => by
      rw [mem_closedBall_zero_iff, not_le] at ha
      have h8 : ∀ y, e.average (fun X => ζ (X - a)) u y = 0 := fun y => by
        refine integral_eq_zero_of_ae (ae_of_all _ fun X => ?_)
        by_cases h9 : ζ (X - a) = 0
        · simp [h9]
        · have h10 : u (e.join X y) = 0 := by
            by_contra h11
            have h12 := hur _ h11
            rw [e.leaving_join] at h12
            have h13 := norm_sub_norm_le a X
            rw [norm_sub_rev] at h13
            linarith [hs _ h9]
          simp [h10]
      simp [h8]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h7]
    have h8 := setIntegral_mono_on (g := fun _ => S) i1.integrableOn
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : Config m)) (r := r + ρ)).ne)
      measurableSet_closedBall fun a _ => hS a
    refine h8.trans (le_of_eq ?_)
    rw [setIntegral_const, Measure.addHaar_real_closedBall _ _ (by positivity), smul_eq_mul]
    simp
  -- The difference.
  have h7 : ∀ p : Fin m × Fin 3,
      ∫ z, |ζ z * e.shift z (e (.inl p.1), p.2)| ≤ ρ := fun p => by
    calc _ ≤ ∫ z, ρ * ζ z := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) (hζi.const_mul ρ)
            (ae_of_all _ fun z => ?_)
          simp only
          rw [abs_mul, abs_of_nonneg (h0 z), mul_comm]
          by_cases h9 : ζ z = 0
          · simp [h9]
          refine mul_le_mul_of_nonneg_right ?_ (h0 z)
          have h10 : e.shift z (e (.inl p.1), p.2) = z p := by
            simp [Division.shift_apply, Division.join]
          rw [h10]
          exact (PiLp.norm_apply_le z p).trans (hs z h9)
      _ = ρ := by rw [integral_const_mul, h1, mul_one]
  calc _ ≤ _ := e.integral_sq_le_average hζ h1 h
    _ ≤ 2 * ((r + ρ) ^ (m * 3) * volume.real (Metric.ball (0 : Config m) 1) * S) +
        2 * (Fintype.card (Fin n × Fin 3) * ∑ p : Fin m × Fin 3, ρ ^ 2 *
          ∫ x, ‖g (e (.inl p.1), p.2) x‖ ^ 2) := by
      gcongr with p
      exact h7 p
    _ = _ := by
      rw [← Finset.mul_sum]
      ring

end MolecularGround
