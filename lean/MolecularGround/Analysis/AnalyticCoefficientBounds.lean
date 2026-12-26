module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Bounds for the derivatives of holomorphic functions

Cauchy's estimate along complex lines bounds the first derivative of a holomorphic function. The
same estimate on smaller and smaller balls bounds all derivatives by factorials.
-/

open Metric
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : E → F} {c x : E} {R M δ : ℝ}

/-- **Cauchy's estimate** for the first derivative at a point with a distance of more than `δ` from
the edge of the ball. -/
lemma analytic_fderiv_ball_le (hf : AnalyticOnNhd ℂ f (ball c R))
    (hM : ∀ y ∈ ball c R, ‖f y‖ ≤ M) (hM0 : 0 ≤ M)
    (hδ : 0 < δ) (hx : dist x c + δ < R) :
    ‖fderiv ℂ f x‖ ≤ M / δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hδ.le) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  let r : ℝ := δ / ‖v‖
  have hr : 0 < r := div_pos hδ hv0
  let L : ℂ → E := fun z => x + z • v
  let g : ℂ → F := f ∘ L
  have hL (z : ℂ) (hz : z ∈ closedBall 0 r) : L z ∈ ball c R := by
    have h1 : ‖z‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hz
    have h2 : ‖z • v‖ ≤ δ := by
      rw [norm_smul]
      exact (le_div_iff₀ hv0).1 h1
    have h3 : dist (L z) x = ‖z • v‖ := by simp [L,dist_eq_norm]
    exact (dist_triangle (L z) x c).trans_lt (by linarith)
  have hLd (z : ℂ) : HasDerivAt L v z := by
    simpa [L,id] using (((hasDerivAt_id z).smul_const v).const_add x)
  have hg : DiffContOnCl ℂ g (ball 0 r) := by
    refine ⟨?_,?_⟩
    · intro z hz
      exact ((hf _ (hL z (ball_subset_closedBall hz))).differentiableAt.comp z
        (hLd z).differentiableAt).differentiableWithinAt
    · exact hf.continuousOn.comp (by fun_prop : Continuous L).continuousOn
        (fun z hz => hL z (closure_ball_subset_closedBall hz))
  have hgM : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ M := by
    intro z hz
    exact hM _ (hL z (sphere_subset_closedBall hz))
  have hc : ‖deriv g 0‖ ≤ M/r :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hg hgM
  have hxc : x ∈ ball c R := by
    rw [mem_ball]
    linarith
  have hg0 : deriv g 0 = fderiv ℂ f x v := by
    have hL0 : L 0 = x := by simp [L]
    have hfd := (hf x hxc).differentiableAt.hasFDerivAt
    rw [← hL0] at hfd
    simpa [g,hL0] using (hfd.comp_hasDerivAt 0 (hLd 0)).deriv
  rw [hg0] at hc
  refine hc.trans_eq ?_
  dsimp [r]
  field_simp

/-- Cauchy's estimate applied `n` times, each time with the distance `δ`. -/
lemma analytic_iteratedFDeriv_margin_le (hf : AnalyticOnNhd ℂ f (ball c R))
    (hM : ∀ y ∈ ball c R, ‖f y‖ ≤ M) (hM0 : 0 ≤ M) (hδ : 0 < δ) :
    ∀ (n : ℕ) (x : E), dist x c + (n : ℝ) * δ < R →
      ‖iteratedFDeriv ℂ n f x‖ ≤ M * (δ⁻¹) ^ n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero,zero_mul,add_zero] at hx
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact hM x hx
  | succ n ih =>
    intro x hx
    have hR : ball c (R-(n : ℝ)*δ) ⊆ ball c R := by
      apply ball_subset_ball
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
    have ha : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n f) (ball c (R-(n : ℝ)*δ)) :=
      (hf.iteratedFDeriv n).mono hR
    have h1 : ∀ y ∈ ball c (R-(n : ℝ)*δ), ‖iteratedFDeriv ℂ n f y‖ ≤ M*(δ⁻¹)^n :=
      fun y hy => ih y (by have := mem_ball.1 hy; linarith)
    have h2 : dist x c + δ < R-(n : ℝ)*δ := by
      push_cast at hx
      linarith
    have h3 := analytic_fderiv_ball_le ha h1 (by positivity) hδ h2
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
    calc
      _ ≤ M * δ⁻¹ ^ n / δ := h3
      _ = M * δ⁻¹ ^ (n+1) := by rw [pow_succ,div_eq_mul_inv,mul_assoc]

/-- In a smaller ball the derivatives of the order `n` are bounded by `n!` times the `n`-th power
of a constant. -/
theorem analytic_iteratedFDeriv_factorial_le (hf : AnalyticOnNhd ℂ f (ball c R))
    (hM : ∀ y ∈ ball c R, ‖f y‖ ≤ M) (hM0 : 0 ≤ M) {r : ℝ} (hr : r < R)
    (hx : x ∈ ball c r) (n : ℕ) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ M * (n.factorial : ℝ) * (Real.exp 1 / (R-r)) ^ n := by
  by_cases hn : n = 0
  · subst n
    simp only [norm_iteratedFDeriv_zero,Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one]
    exact hM x (ball_subset_ball hr.le hx)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  let δ := (R-r)/(n : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.2 hr) hn0
  have hδn : (n : ℝ)*δ = R-r := by dsimp [δ]; field_simp
  have hdist : dist x c + (n : ℝ)*δ < R := by
    rw [hδn]
    have := mem_ball.1 hx
    linarith
  have h1 := analytic_iteratedFDeriv_margin_le hf hM hM0 hδ n x hdist
  have h2 : (n : ℝ)^n ≤ (n.factorial : ℝ)*(Real.exp 1)^n := by
    have hh := (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos n) :
      0 < (n.factorial : ℝ))).1 (Real.pow_div_factorial_le_exp n (by positivity) n)
    rw [← Real.exp_nat_mul]
    simp only [mul_one]
    linarith
  have hinv : δ⁻¹ = (n : ℝ)/(R-r) := by
    dsimp [δ]
    exact inv_div _ _
  rw [hinv, div_pow] at h1
  calc
    _ ≤ M * ((n : ℝ)^n / (R-r)^n) := h1
    _ ≤ M * (((n.factorial : ℝ)*(Real.exp 1)^n)/(R-r)^n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) hM0
    _ = M * (n.factorial : ℝ) * (Real.exp 1/(R-r))^n := by
      rw [div_pow]
      ring

end MolecularGround
