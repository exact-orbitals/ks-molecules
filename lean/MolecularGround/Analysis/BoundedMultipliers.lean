module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Multiplication by a bounded matrix that depends on a parameter

A bounded measurable function with values in matrices acts on the vectors in `L²`. If the matrix is
holomorphic in a parameter at each point, with one bound for all points, then the operator is
holomorphic in the operator norm (`differentiableOn_multiplier`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

section Taylor

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- The error of the first-order approximation of a bounded holomorphic function. -/
lemma norm_sub_sub_deriv_le {f : ℂ → G} {z₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball z₀ (3 * r))) (hC : ∀ z ∈ ball z₀ (3 * r), ‖f z‖ ≤ C) :
    ‖deriv f z₀‖ ≤ 2 * C / r ∧ ∀ z ∈ ball z₀ r,
      ‖f z - f z₀ - (z - z₀) • deriv f z₀‖ ≤ 4 * C / r ^ 2 * ‖z - z₀‖ ^ 2 := by
  have hsub : ∀ {w : ℂ} {a : ℝ}, w ∈ ball z₀ a → closedBall w (r / 2) ⊆ ball z₀ (a + r) := by
    intro w a hw y hy
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hy
    linarith [dist_triangle y w z₀]
  have h1 : ∀ w ∈ ball z₀ (2 * r), ‖deriv f w‖ ≤ 2 * C / r := by
    intro w hw
    have hs := hsub hw
    rw [show 2 * r + r = 3 * r by ring] at hs
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      ((hf.mono hs).diffContOnCl_ball subset_rfl)
      fun y hy => hC y (hs (sphere_subset_closedBall hy))
    exact h.trans_eq (by field_simp)
  have hd : DifferentiableOn ℂ (deriv f) (ball z₀ (3 * r)) := hf.deriv isOpen_ball
  have h2 : ∀ w ∈ ball z₀ r, ‖deriv (deriv f) w‖ ≤ 4 * C / r ^ 2 := by
    intro w hw
    have hs := hsub hw
    rw [show r + r = 2 * r by ring] at hs
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (((hd.mono (ball_subset_ball (by linarith))).mono hs).diffContOnCl_ball subset_rfl)
      fun y hy => h1 y (hs (sphere_subset_closedBall hy))
    exact h.trans_eq (by field_simp; ring)
  have h0 : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z₀ (mem_ball_self (by positivity)))
  refine ⟨h1 z₀ (mem_ball_self (by positivity)), fun z hz => ?_⟩
  have hz' : closedBall z₀ ‖z - z₀‖ ⊆ ball z₀ r := closedBall_subset_ball (by
    rwa [mem_ball, dist_eq_norm] at hz)
  have hnhds : ∀ w ∈ ball z₀ r, ball z₀ (3 * r) ∈ 𝓝 w := fun w hw =>
    isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw)
  have h3 : ∀ w ∈ closedBall z₀ ‖z - z₀‖, ‖deriv f w - deriv f z₀‖ ≤
      4 * C / r ^ 2 * ‖z - z₀‖ := by
    intro w hw
    refine ((convex_ball z₀ r).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (hd.differentiableAt (hnhds y hy))) h2 h0 (hz' hw)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [mem_closedBall, dist_eq_norm] at hw
  have h4 := (convex_closedBall z₀ ‖z - z₀‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => f w - (w - z₀) • deriv f z₀) (f' := fun w => deriv f w - deriv f z₀)
    (fun w hw => by
      have h5 := (hf.differentiableAt (hnhds w (hz' hw))).hasDerivAt
      have h6 := ((hasDerivAt_id w).sub_const z₀).smul_const (deriv f z₀)
      rw [one_smul] at h6
      exact (h5.sub h6).hasDerivWithinAt) h3
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  simp only [sub_self, zero_smul, sub_zero] at h4
  rw [show f z - f z₀ - (z - z₀) • deriv f z₀ = f z - (z - z₀) • deriv f z₀ - f z₀ by abel]
  exact h4.trans_eq (by ring)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open scoped Classical in
/-- A bounded function as an element of `L^∞`. -/
def multiplier (μ : Measure X) (B : X → G) : Lp G ∞ μ := if h : MemLp B ∞ μ then h.toLp else 0

omit [NormedSpace ℂ G] [CompleteSpace G] in
lemma multiplier_ae {B : X → G} (h : MemLp B ∞ μ) : multiplier μ B =ᵐ[μ] B := by
  rw [multiplier, dite_eq_left h]
  exact h.coeFn_toLp

/-- **A bounded function that is holomorphic in a parameter.** -/
theorem differentiableOn_multiplier {O : Set ℂ} (hO : IsOpen O) {B : ℂ → X → G} {C : ℝ}
    (hm : ∀ z ∈ O, AEStronglyMeasurable (B z) μ) (hd : ∀ x, DifferentiableOn ℂ (fun z => B z x) O)
    (hC : ∀ z ∈ O, ∀ x, ‖B z x‖ ≤ C) :
    DifferentiableOn ℂ (fun z => multiplier μ (B z)) O ∧
      ∀ z ∈ O, deriv (fun z => multiplier μ (B z)) z =ᵐ[μ] fun x => deriv (fun y => B y x) z := by
  have hL : ∀ z ∈ O, MemLp (B z) ∞ μ := fun z hz =>
    memLp_top_of_bound (hm z hz) C (ae_of_all _ (hC z hz))
  set F : ℂ → Lp G ∞ μ := fun z => multiplier μ (B z)
  have hF : ∀ z ∈ O, F z =ᵐ[μ] B z := fun z hz => multiplier_ae (hL z hz)
  suffices h : ∀ z₀ ∈ O, ∃ F' : Lp G ∞ μ, HasDerivAt F F' z₀ ∧
      F' =ᵐ[μ] fun x => deriv (fun y => B y x) z₀ from
    ⟨fun z hz => (h z hz).choose_spec.1.differentiableAt.differentiableWithinAt,
      fun z hz => by rw [(h z hz).choose_spec.1.deriv]; exact (h z hz).choose_spec.2⟩
  intro z₀ hz₀
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO z₀ hz₀
  set r : ℝ := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have hball : ball z₀ (3 * r) ⊆ O := by rwa [show 3 * r = R by rw [hr]; ring]
  have hr1 : ball z₀ r ⊆ O := (ball_subset_ball (by linarith)).trans hball
  have hT := fun x => norm_sub_sub_deriv_le hr0 ((hd x).mono hball)
    fun z hz => hC z (hball hz) x
  -- The derivative is measurable, as a limit of difference quotients.
  have hdm : AEStronglyMeasurable (fun x => deriv (fun z => B z x) z₀) μ := by
    let h : ℕ → ℂ := fun k => ((r / 2 * (1 / ((k : ℝ) + 1)) : ℝ) : ℂ)
    have hh0 : ∀ k, h k ≠ 0 := fun k => Complex.ofReal_ne_zero.2 (by positivity)
    have hh1 : Tendsto h atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
      rw [mul_zero] at this
      have h0 := (Complex.continuous_ofReal.tendsto 0).comp this
      rwa [Complex.ofReal_zero] at h0
    have hh2 : ∀ k, z₀ + h k ∈ O := by
      intro k
      refine hr1 ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k x => (h k)⁻¹ • (B (z₀ + h k) x - B z₀ x))
      (fun k => ((hm _ (hh2 k)).sub (hm z₀ hz₀)).const_smul _) (ae_of_all _ fun x => ?_)
    have h1 := ((hd x).differentiableAt (hO.mem_nhds hz₀)).hasDerivAt.tendsto_slope_zero
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hh1, Eventually.of_forall hh0⟩)
  have hDL : MemLp (fun x => deriv (fun z => B z x) z₀) ∞ μ :=
    memLp_top_of_bound hdm _ (ae_of_all _ fun x => (hT x).1)
  refine ⟨hDL.toLp, ?_, hDL.coeFn_toLp⟩
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun z => ‖z - z₀‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (4 * |C| / r ^ 2) ?_
    filter_upwards [ball_mem_nhds z₀ hr0] with z hz
    have hzO := hr1 hz
    have h0 : ∀ᵐ x ∂μ, ‖(F z - F z₀ - (z - z₀) • hDL.toLp) x‖ ≤
        4 * |C| / r ^ 2 * ‖‖z - z₀‖ ^ 2‖ := by
      filter_upwards [Lp.coeFn_sub (F z - F z₀) ((z - z₀) • hDL.toLp), Lp.coeFn_sub (F z) (F z₀),
        Lp.coeFn_smul (z - z₀) hDL.toLp, hDL.coeFn_toLp, hF z hzO, hF z₀ hz₀]
        with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, norm_pow, norm_norm]
      refine ((hT x).2 z hz).trans ?_
      gcongr
      exact le_abs_self C
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact eLpNormEssSup_le_of_ae_bound h0
  · have h2 : (fun z : ℂ => ‖z - z₀‖) =o[𝓝 z₀] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      exact tendsto_norm_sub_self z₀
    have h3 := h2.mul_isBigO (Asymptotics.isBigO_refl (fun z : ℂ => ‖z - z₀‖) (𝓝 z₀))
    simp only [one_mul, ← sq] at h3
    exact Asymptotics.isLittleO_norm_right.1 h3

end Taylor

section Matrices

variable {κ : Type*} [Fintype κ]

/-- The action of matrices on vectors. -/
def matrixAction : (κ → κ → ℂ) →L[ℂ] EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 fun i => ∑ j, B i j * v j
          map_add' := fun v w => by
            ext i
            simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            ext i
            simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun B B' => by
        ext v i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c B => by
        ext v i
        simp [Finset.mul_sum, mul_assoc] }

@[simp] lemma matrixAction_apply (B : κ → κ → ℂ) (v : EuclideanSpace ℂ κ) (i : κ) :
    matrixAction B v i = ∑ j, B i j * v j := rfl

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Multiplication by a bounded matrix. -/
def matrixOperator : Lp (κ → κ → ℂ) ∞ μ →L[ℂ]
    Lp (EuclideanSpace ℂ κ) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ κ) 2 μ :=
  matrixAction.holderL μ ∞ 2 2

lemma matrixOperator_ae (B : Lp (κ → κ → ℂ) ∞ μ) (U : Lp (EuclideanSpace ℂ κ) 2 μ) :
    matrixOperator B U =ᵐ[μ] fun x => matrixAction (B x) (U x) :=
  ContinuousLinearMap.coeFn_holder _ B U

lemma inner_matrixOperator (B : Lp (κ → κ → ℂ) ∞ μ) (V U : Lp (EuclideanSpace ℂ κ) 2 μ) :
    ⟪V, matrixOperator B U⟫_ℂ = ∫ x, ∑ i, star (V x i) * ∑ j, B x i j * U x j ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [matrixOperator_ae B U] with x hx
  rw [hx, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [matrixAction_apply, RCLike.inner_apply, mul_comm]
    rfl

end Matrices

end MolecularGround
