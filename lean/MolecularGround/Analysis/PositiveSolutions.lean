module

public import MolecularGround.Analysis.PointValues

/-!
# Positive solutions have a positive lower bound

Let `g ≥ 0` satisfy `Δg ≤ C g` near every ball, in the sense of distributions, and let `g` not be
zero. Then `g` has a positive lower bound on every ball (`exists_pos_le_of_supersolution`). The test
functions have a pole at the point in question and a support that contains the whole ball, so one
estimate is enough.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-- A test function times a locally integrable function is integrable. -/
lemma IsTest.integrable_mul {η g : R3 → ℝ} (hη : IsTest η) (hg : LocallyIntegrable g volume) :
    Integrable fun x => η x * g x :=
  hg.integrable_smul_left_of_hasCompactSupport hη.smooth.continuous hη.compact

/-- **A positive lower bound.** -/
theorem exists_pos_le_of_supersolution {g : R3 → ℝ} (hg : LocallyIntegrable g volume)
    (hg0 : ∀ᵐ x, 0 ≤ g x) (hne : ¬ g =ᵐ[volume] 0)
    (h : ∀ R, ∃ C : ℝ, ∀ η : R3 → ℝ, IsTest η → (∀ x, 0 ≤ η x) → tsupport η ⊆ ball 0 R →
      ∫ x, Δ η x * g x ≤ C * ∫ x, η x * g x) (R : ℝ) :
    ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ g x := by
  -- a ball on which `g` is not zero
  obtain ⟨S, hS1, hRS, hI⟩ : ∃ S : ℝ, 1 ≤ S ∧ R ≤ S ∧ 0 < ∫ x in ball (0 : R3) S, g x := by
    by_contra! hcon
    refine hne ?_
    have h1 : ∀ k : ℕ, ∀ᵐ x, x ∈ ball (0 : R3) (max 1 R + k) → g x = 0 := fun k => by
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have h2 := hcon (max 1 R + k) (by linarith [le_max_left 1 R]) (by linarith [le_max_right 1 R])
      have h3 : IntegrableOn g (ball 0 (max 1 R + k)) :=
        (hg.integrableOn_isCompact (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall
      have h4 := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hg0) h3).1
        (le_antisymm h2 (integral_nonneg_of_ae (ae_restrict_of_ae hg0)))
      exact (ae_restrict_iff' measurableSet_ball).1 h4
    filter_upwards [ae_all_iff.2 h1] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact hx k (by rw [mem_ball_zero_iff]; linarith [le_max_left 1 R])
  obtain ⟨C, hC⟩ := h (6 * S)
  obtain ⟨τ, hτ, M, hM, hpole⟩ := exists_le_laplacian_pole (ι := Fin 3) (by simp)
    (by linarith : 0 < 4 * S) (C + 1)
  obtain ⟨Λ, hΛ, hker⟩ := exists_integral_pointKernel_le
  set κ : ℝ := (3 * S)⁻¹ * expNegInvGlue (S / τ) with hκ
  have hκ0 : 0 < κ := mul_pos (by positivity) (expNegInvGlue.pos_of_pos (by positivity))
  set I : ℝ := ∫ x in ball (0 : R3) S, g x
  refine ⟨κ * I / (M * Λ + 1), by positivity, ?_⟩
  filter_upwards [ae_tendsto_integral_kernel hg (4 * S), hg0] with c hc hgc hcR
  obtain ⟨hc1, hc2⟩ := hc
  have hcS : ‖c‖ < S := hcR.trans_le hRS
  -- the test functions
  have ht : ∀ ε, 0 < ε → IsTest (pole c (4 * S) τ ε) := fun ε hε => isTest_pole hτ hε
  have hsupp : ∀ ε, tsupport (pole c (4 * S) τ ε) ⊆ ball 0 (6 * S) := fun ε => by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall :
      tsupport (pole c (4 * S) τ ε) ⊆ closedBall c (4 * S)).trans fun x hx => ?_
    · rw [mem_closedBall_iff_norm]
      by_contra! h1
      exact hx (pole_eq_zero hτ h1.le)
    · rw [mem_closedBall_iff_norm] at hx
      rw [mem_ball_zero_iff]
      have := norm_add_le (x - c) c
      rw [sub_add_cancel] at this
      linarith
  have hlow : ∀ x ∈ ball (0 : R3) S, κ ≤ pole c (4 * S) τ 1 x := fun x hx => by
    rw [mem_ball_zero_iff] at hx
    have h1 : ‖x - c‖ < 2 * S := (norm_sub_le x c).trans_lt (by linarith)
    have h2 : √(1 ^ 2 + ‖x - c‖ ^ 2) ≤ 3 * S := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [norm_nonneg (x - c)]
    refine mul_le_mul (inv_anti₀ (by positivity) h2) (expNegInvGlue.monotone ?_)
      (expNegInvGlue.nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  -- the estimate for one test function
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), κ * I ≤ M * ((∫ x, pointKernel c ε x *
      (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x) + g c * Λ) := by
    filter_upwards [hc1, Ioc_mem_nhdsGT zero_lt_one] with ε hi hε
    obtain ⟨hk1, hk2⟩ := hker c ε hε.1
    have i1 := (ht ε hε.1).integrable_mul hg
    have i2 := (ht ε hε.1).laplacian.integrable_mul hg
    have h1 := hC _ (ht ε hε.1) pole_nonneg (hsupp ε)
    have h2 : κ * I ≤ ∫ x, pole c (4 * S) τ ε x * g x := by
      rw [← integral_const_mul]
      refine le_trans (integral_mono_ae ?_ i1.integrableOn ?_) (setIntegral_le_integral i1
        (hg0.mono fun x hx => mul_nonneg (pole_nonneg x) hx))
      · exact ((hg.integrableOn_isCompact (isCompact_closedBall 0 S)).mono_set
          ball_subset_closedBall).const_mul κ
      · filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hg0] with x hx hx0
        exact mul_le_mul_of_nonneg_right ((hlow x hx).trans (pole_anti hτ hε.1 hε.2 x)) hx0
    have i3 := hi.add (hk1.const_mul (g c))
    have h3 : ∫ x, pole c (4 * S) τ ε x * g x ≤ ∫ x, ((Δ (pole c (4 * S) τ ε) x * g x -
        C * (pole c (4 * S) τ ε x * g x)) + M * (pointKernel c ε x *
          (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x + g c * pointKernel c ε x)) := by
      refine integral_mono_ae i1 ((i2.sub (i1.const_mul C)).add (i3.const_mul M)) ?_
      filter_upwards [hg0, Measure.ae_ne volume c] with x hx hxc
      have h4 := mul_le_mul_of_nonneg_right (hpole c ε hε.1 x hxc) hx
      have h5 : (if ‖x - c‖ < 4 * S then ε ^ 2 / (‖x - c‖ * (‖x - c‖ ^ 2 + ε ^ 2) ^ 2) else 0) *
          g x ≤ pointKernel c ε x * (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x +
            g c * pointKernel c ε x := by
        have h6 := pointKernel_nonneg c ε x
        by_cases h7 : ‖x - c‖ < 4 * S
        · rw [ite_eq_left h7, Set.indicator_of_mem (mem_ball_iff_norm.2 h7)]
          have h8 : g x ≤ ‖g x - g c‖ + g c := by
            rw [Real.norm_eq_abs]
            linarith [le_abs_self (g x - g c)]
          calc _ ≤ pointKernel c ε x * (‖g x - g c‖ + g c) := mul_le_mul_of_nonneg_left h8 h6
            _ = _ := by ring
        · rw [ite_eq_right h7, zero_mul]
          exact add_nonneg (mul_nonneg h6 (Set.indicator_nonneg (fun _ _ => norm_nonneg _) x))
            (mul_nonneg hgc h6)
      have h6 := mul_le_mul_of_nonneg_left h5 hM
      linarith
    have h4 : ∫ x, ((Δ (pole c (4 * S) τ ε) x * g x - C * (pole c (4 * S) τ ε x * g x)) +
        M * (pointKernel c ε x * (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x +
          g c * pointKernel c ε x)) = ((∫ x, Δ (pole c (4 * S) τ ε) x * g x) -
        C * ∫ x, pole c (4 * S) τ ε x * g x) + M * ((∫ x, pointKernel c ε x *
          (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x) +
            g c * ∫ x, pointKernel c ε x) := by
      have i4 : Integrable fun x => Δ (pole c (4 * S) τ ε) x * g x -
        C * (pole c (4 * S) τ ε x * g x) := i2.sub (i1.const_mul C)
      have i5 : Integrable fun x => M * (pointKernel c ε x *
        (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x + g c * pointKernel c ε x) :=
        i3.const_mul M
      rw [integral_add i4 i5, integral_sub i2 (i1.const_mul C), integral_const_mul,
        integral_const_mul, integral_add hi (hk1.const_mul (g c)), integral_const_mul]
    have h5 := mul_le_mul_of_nonneg_left hk2 hgc
    have h6 := mul_le_mul_of_nonneg_left h5 hM
    linarith
  have h1 : Tendsto (fun ε => M * ((∫ x, pointKernel c ε x *
      (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x) + g c * Λ)) (𝓝[>] 0)
      (𝓝 (M * (0 + g c * Λ))) := (hc2.add_const _).const_mul M
  have h2 := ge_of_tendsto h1 key
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end MolecularGround
