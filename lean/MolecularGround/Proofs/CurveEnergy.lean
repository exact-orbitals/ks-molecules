module

public import MolecularGround.Analysis.CurveFlux

/-!
# The energy estimate on the curve

The rate of the weight decreases in `t` as fast as the transport of the weighted norm needs
(`exists_transport_bound`). So the derivative of the weighted norm is at most a constant times the
norm, and the integration in `t` gives `CurveEnergyBound`.
-/

open MeasureTheory Set

public section

namespace MolecularGround

/-- **The energy estimate on the curve.** -/
theorem curveEnergyBound : CurveEnergyBound := by
  intro mol n E D C hD hC
  obtain ⟨Q, hQ1, hQ⟩ := exists_transport_bound mol n E hD hC
  have hQD : 0 < 8 * Q / (3 * D) := by positivity
  refine ⟨2 * Q + 8 * Q / (3 * D), by linarith, fun T hT Y hY σ hσ Ψ u g h δ hδ hδD => ?_⟩
  set P : ℝ := 2 * Q + 8 * Q / (3 * D) with hP
  have hT1 : 1 ≤ 1 + T := by linarith
  have hX1 : 1 ≤ (1 + T) ^ P := Real.one_le_rpow hT1 (by linarith)
  have hXQ : (1 + T) ^ Q ≤ (1 + T) ^ P := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hXT : T * (1 + T) ^ Q ≤ (1 + T) ^ P := by
    calc T * (1 + T) ^ Q ≤ (1 + T) * (1 + T) ^ Q := by gcongr; linarith
      _ = (1 + T) ^ (Q + 1) := by rw [mul_comm, ← Real.rpow_add_one (by linarith)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  set K : ℝ := Q * (1 + T) ^ Q with hK
  have hK0 : 0 < K := by positivity
  have hKP : K ≤ P * (1 + T) ^ P := mul_le_mul (by linarith) hXQ (by positivity) (by linarith)
  have hKT : K * T ≤ Q * (1 + T) ^ P := by
    rw [hK, mul_assoc, mul_comm _ T]
    exact mul_le_mul_of_nonneg_left hXT (by linarith)
  have hY0 : 0 < Y := lt_of_lt_of_le (hK0.trans_le hKP) hY
  have hM : ∀ x : Config n, 1 ≤ slopeRadius σ x := hσ.one_le_slopeRadius hY0.le
  -- The rate of the weight stays between `D / 2` and `D`.
  set c : ℝ → ℝ := fun t => D - δ - K * t / Y with hc
  have hc1 : ∀ t ∈ Icc 0 T, K * t / Y ≤ 3 * D / 8 := fun t ht => by
    rw [div_le_iff₀ hY0]
    calc K * t ≤ K * T := mul_le_mul_of_nonneg_left ht.2 hK0.le
      _ ≤ Q * (1 + T) ^ P := hKT
      _ = 3 * D / 8 * (8 * Q / (3 * D) * (1 + T) ^ P) := by field_simp
      _ ≤ 3 * D / 8 * Y := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (by linarith) (by linarith)).trans hY) (by positivity)
  have hc2 : ∀ t ∈ Icc 0 T, D / 2 ≤ c t ∧ c t < D := fun t ht => by
    have h1 : 0 ≤ K * t / Y := div_nonneg (mul_nonneg hK0.le ht.1) hY0.le
    exact ⟨by simp only [hc]; linarith [hc1 t ht], by simp only [hc]; linarith⟩
  have hc3 : ∀ t, HasDerivAt c (-(K / Y)) t := fun t => by
    have h1 := (((hasDerivAt_id t).const_mul K).div_const Y).const_sub (D - δ)
    simpa [hc] using h1
  -- The derivative of the weighted norm.
  set N : ℝ → ℝ := fun t => ∫ x, Real.exp (2 * c t * slopeRadius σ x) * ‖u t x‖ ^ 2 with hN
  have h1 : ∀ t ∈ Icc 0 T, ∃ N', HasDerivWithinAt N N' (Icc 0 T) t ∧ N' ≤ 2 * K * N t := by
    intro t ht
    refine ⟨_, h.transport (slopeRadius σ) (continuous_slopeRadius hσ.smooth.continuous)
      (fun x => ⟨by linarith [hM x], slopeRadius_le hσ x⟩) c (fun _ => -(K / Y))
      (fun s hs => ⟨by linarith [(hc2 s hs).1], (hc2 s hs).2, (hc3 s).hasDerivWithinAt⟩) t ht, ?_⟩
    obtain ⟨hu, hg⟩ := h.decay (D / 2) (by linarith) t ht
    have hl : 0 ≤ c t := by linarith [(hc2 t ht).1]
    have hr : 0 < D / 2 := by linarith
    have h2 := hQ T hT Y (hKP.trans hY) σ hσ t ht (u t) (g t) (h.solution t ht) (D / 2) hr hu hg
      (c t) ⟨(hc2 t ht).1, (hc2 t ht).2.le⟩
    have i1 := hσ.integrable_transport (t := t) hY0.le hl hr hu hg
    have i2 : Integrable fun x => Real.exp (2 * c t * slopeRadius σ x) *
        ((1 + slopeRadius σ x / Y) * ‖u t x‖ ^ 2) := by
      simp only [hσ.exp_mul_one_add hY0]
      exact (hσ.integrable_weight_sq hY0.le hY0.le hl hr hu).const_mul _
    have i3 : Integrable fun x => Real.exp (2 * c t * slopeRadius σ x) * ‖u t x‖ ^ 2 :=
      integrable_exp_slopeRadius hσ hD (hc2 t ht).2
        (h.solution t ht).hasH1Gradient.memLp.aestronglyMeasurable
        fun r hr => (h.decay r hr t ht).1
    have h3 : ∀ x, Real.exp (2 * c t * slopeRadius σ x) *
        (-(K / Y) * slopeRadius σ x * ‖u t x‖ ^ 2 + (star (u t x) * ∑ p, -(σ (x p) * Complex.I) /
          curveSpeed σ t (x p) * g t p x).re) =
        Real.exp (2 * c t * slopeRadius σ x) *
          (star (u t x) * ∑ p, curveVelocity σ t (x p) * g t p x).re +
        (K * (Real.exp (2 * c t * slopeRadius σ x) * ‖u t x‖ ^ 2) -
          K * (Real.exp (2 * c t * slopeRadius σ x) *
            ((1 + slopeRadius σ x / Y) * ‖u t x‖ ^ 2))) := fun x => by
      simp only [curveVelocity]
      ring
    have h4 := (integral_add i1 ((i3.const_mul K).sub (i2.const_mul K))).trans
      (congrArg _ (integral_sub (i3.const_mul K) (i2.const_mul K)))
    rw [integral_const_mul, integral_const_mul] at h4
    rw [integral_congr_ae (.of_forall h3)]
    refine (congrArg (2 * ·) h4).trans_le ?_
    simp only [hN]
    linarith
  choose! N' hN' hle using h1
  -- The integration in `t`.
  have h2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => Real.exp (-(2 * K) * t) * N t)
      (Real.exp (-(2 * K) * t) * (N' t - 2 * K * N t)) (Icc 0 T) t := fun t ht => by
    have h3 := (((hasDerivAt_id t).const_mul (-(2 * K))).exp.hasDerivWithinAt
      (s := Icc 0 T)).mul (hN' t ht)
    refine h3.congr_deriv ?_
    simp only [id]
    ring
  intro t ht
  have h3 : Real.exp (-(2 * K) * t) * N t ≤ Real.exp (-(2 * K) * 0) * N 0 :=
    image_le_of_deriv_right_le_deriv_boundary (fun s hs => (h2 s hs).continuousWithinAt)
      (fun s hs => (h2 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      le_rfl continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.2 (hle s (Ico_subset_Icc_self hs)))) ht
  have h4 : N 0 = ∫ x, Real.exp (2 * (D - δ) * slopeRadius σ x) * ‖Ψ x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h.zero] with x hx
    simp only [hc, hx, mul_zero, zero_div, sub_zero]
  have h5 : N t ≤ Real.exp (2 * K * t) * N 0 := by
    rw [mul_zero, Real.exp_zero, one_mul] at h3
    calc N t = Real.exp (2 * K * t) * (Real.exp (-(2 * K) * t) * N t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  have hN0 : 0 ≤ N 0 := integral_nonneg fun x => by positivity
  rw [← h4]
  refine le_trans ?_ (h5.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN0))
  · refine integral_mono_of_nonneg (.of_forall fun x => by positivity)
      (integrable_exp_slopeRadius hσ hD (hc2 t ht).2
        (h.solution t ht).hasH1Gradient.memLp.aestronglyMeasurable
        fun r hr => (h.decay r hr t ht).1) (.of_forall fun x => ?_)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have h6 : K * t / Y ≤ P * (1 + T) ^ P * t / Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKP ht.1) hY0.le
    exact mul_le_mul_of_nonneg_right (by simp only [hc]; linarith) (by linarith [hM x])
  · calc 2 * K * t ≤ 2 * (K * T) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 hK0.le) zero_le_two
      _ ≤ 2 * Q * (1 + T) ^ P := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end MolecularGround
