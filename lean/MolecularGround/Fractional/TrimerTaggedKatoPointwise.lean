module

public import MolecularGround.Fractional.TrimerNeutralNormKato
public import MolecularGround.Analysis.Modulus

/-! Pointwise regularized Kato inequality in the tagged spectator Hilbert space. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Regularized length in a spectator Hilbert space. -/
def taggedSoftNorm (ε : ℝ) (v : H) : ℝ := Real.sqrt (‖v‖ ^ 2 + ε ^ 2)

theorem taggedSoftNorm_pos {ε : ℝ} (hε : 0 < ε) (v : H) :
    0 < taggedSoftNorm ε v :=
  Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))

theorem norm_le_taggedSoftNorm (ε : ℝ) (v : H) : ‖v‖ ≤ taggedSoftNorm ε v :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem taggedSoftNorm_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (taggedSoftNorm ε : H → ℝ) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun v =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'

private theorem partialDeriv_real_inner {u v : R3 → H} {x : R3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    partialDeriv i (fun y => ⟪u y,v y⟫_ℝ) x =
      ⟪u x,partialDeriv i v x⟫_ℝ + ⟪partialDeriv i u x,v x⟫_ℝ := by
  unfold partialDeriv
  exact fderiv_inner_apply ℝ hu hv _

private theorem norm_sq_partial {u : R3 → H} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    (partialDeriv i (fun y => ‖u y‖ ^ 2)) =
      fun y => 2 * ⟪u y,partialDeriv i u y⟫_ℝ := by
  funext x
  have hd := hu.differentiable (by simp) x
  simp only [← real_inner_self_eq_norm_sq, partialDeriv_real_inner hd hd,
    real_inner_comm (partialDeriv i u x) (u x), two_mul]

/-- The norm-squared Laplacian keeps the full real inner product in the
spectator Hilbert space. -/
theorem taggedNorm_sq_laplacian {u : R3 → H} (hu : ContDiff ℝ ∞ u) (x : R3) :
    Δ (fun y => ‖u y‖ ^ 2) x =
      2 * ⟪u x, Δ u x⟫_ℝ + 2 * ∑ i, ‖partialDeriv i u x‖ ^ 2 := by
  have hs : ContDiff ℝ ∞ (fun y => ‖u y‖ ^ 2) := (contDiff_norm_sq ℝ).comp hu
  rw [laplacian_eq_sum_partialDeriv hs,
    laplacian_eq_sum_partialDeriv hu, inner_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_partial hu i]
  let f := fun y => ⟪u y,partialDeriv i u y⟫_ℝ
  have hd := hu.differentiable (by simp) x
  have hd' := (contDiff_partialDeriv hu i).differentiable (by simp) x
  have hf : DifferentiableAt ℝ f x := hd.inner ℝ hd'
  rw [partialDeriv_mul (differentiableAt_const _) hf, partialDeriv_real_inner hd hd']
  have h0 : partialDeriv i (fun _ : R3 => (2 : ℝ)) x = 0 := by simp [partialDeriv]
  rw [h0, zero_mul, add_zero, real_inner_self_eq_norm_sq]
  ring

/-- The regularized norm is a subsolution with the exact directional source. -/
theorem taggedSoftNorm_laplacian_lower {u : R3 → H} (hu : ContDiff ℝ ∞ u)
    {ε : ℝ} (hε : 0 < ε) (x : R3) :
    ⟪u x, Δ u x⟫_ℝ / taggedSoftNorm ε (u x) ≤ Δ (fun y => taggedSoftNorm ε (u y)) x := by
  let ρ := fun y => ‖u y‖ ^ 2
  let T := ∑ i, ‖partialDeriv i u x‖ ^ 2
  let A := ⟪u x, Δ u x⟫_ℝ
  let V := A / (2 * ρ x)
  have hρ : ContDiffOn ℝ ∞ ρ univ := ((contDiff_norm_sq ℝ).comp hu).contDiffOn
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : 2 * V * ρ x = A := by
    by_cases h : ρ x = 0
    · have hz : u x = 0 := norm_eq_zero.mp ((sq_eq_zero_iff.mp h))
      simp [h,A,hz]
    · dsimp only [V]
      field_simp [h]
  have hL : 4 * V * ρ x + 2 * T ≤ Δ ρ x := by
    rw [taggedNorm_sq_laplacian hu]
    change 4 * V * ρ x + 2 * T ≤ 2 * A + 2 * T
    linarith only [he]
  have hG : (∑ i, partialDeriv i ρ x ^ 2) ≤ 4 * ρ x * T := by
    change _ ≤ (4 * ρ x) * ∑ i, ‖partialDeriv i u x‖ ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show partialDeriv i ρ x = _ from congrFun (norm_sq_partial hu i) x]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u x) (partialDeriv i u x)) 2
    rw [sq_abs,mul_pow] at h
    change (2 * ⟪u x,partialDeriv i u x⟫_ℝ) ^ 2 ≤ (4 * ‖u x‖ ^ 2) * ‖partialDeriv i u x‖ ^ 2
    nlinarith only [h]
  have h := density_sqrt_add_laplacian_lower isOpen_univ hρ (mem_univ x)
    (fun _ _ => sq_nonneg _) hε hT hL hG
  change 2 * V * ρ x / taggedSoftNorm ε (u x) ≤ Δ (fun y => taggedSoftNorm ε (u y)) x at h
  rwa [he] at h

end MolecularGround.Fractional.ReciprocalCrossing
