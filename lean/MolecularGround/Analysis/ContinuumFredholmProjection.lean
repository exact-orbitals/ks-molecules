module

public import Mathlib

/-! # Finite-dimensional compression of a compact operator on a Hilbert space

A local analytic Fredholm reduction starts with a finite-dimensional orthogonal
projection P whose compression error (I−P)K is small. This is proved directly by
a finite net of the compact image of the unit ball, rather than assuming a
finite-rank approximation theorem. -/

open Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuum_compact_projection_approx (K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : H →L[ℂ] H,
      (∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ ∀ x, P x ∈ V) ∧
      P * P = P ∧ ‖K - P.comp K‖ ≤ ε := by
  have hK' : IsCompactOperator K.toLinearMap := hK
  let A := closure (K '' closedBall (0:H) 1)
  have hA : IsCompact A := hK'.isCompact_closure_image_closedBall 1
  obtain ⟨t,ht,hcover⟩ := Metric.totallyBounded_iff.1 hA.totallyBounded (ε/4) (by positivity)
  let V := Submodule.span ℂ t
  letI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ ht
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  let P := V.starProjection
  refine ⟨P,⟨V,inferInstance,fun x => V.starProjection_apply_mem x⟩,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change P (P x) = P x
    exact Submodule.starProjection_eq_self_iff.2 (V.starProjection_apply_mem x)
  let T := K - P.comp K
  have hnorm₁ : ∀ x : H, ‖x‖ ≤ 1 → ‖T x‖ ≤ ε := by
    intro x hx
    have hmem : K x ∈ A := subset_closure ⟨x, by simpa [Metric.mem_closedBall,dist_eq_norm] using hx,rfl⟩
    have hcov := hcover hmem
    simp only [mem_iUnion, Metric.mem_ball] at hcov
    obtain ⟨y,hyt,hy⟩ := hcov
    have hyV : y ∈ V := Submodule.subset_span hyt
    have hPy : P y = y := Submodule.starProjection_eq_self_iff.2 hyV
    have hPbound : ‖P (K x-y)‖ ≤ ‖K x-y‖ := by
      have h := P.le_opNorm (K x-y)
      exact h.trans (by simpa using mul_le_mul_of_nonneg_right V.starProjection_norm_le (norm_nonneg (K x-y)))
    have hT : T x = (K x-y)-P (K x-y) := by
      change K x-P (K x) = _
      rw [map_sub,hPy]
      abel
    rw [hT]
    have hy' : ‖K x-y‖ < ε/4 := by simpa [dist_eq_norm] using hy
    have hh := norm_sub_le (K x-y) (P (K x-y))
    linarith
  apply ContinuousLinearMap.opNorm_le_bound T hε.le
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    let y := (↑‖x‖⁻¹ : ℂ) • x
    have hy : ‖y‖ ≤ 1 := by
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le),
        inv_mul_cancel₀ hxpos.ne']
    have h := hnorm₁ y hy
    have hxy : x = (↑‖x‖ : ℂ) • y := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    conv_lhs => rw [hxy]
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hxpos.le]
    exact (mul_le_mul_of_nonneg_left h hxpos.le).trans (by rw [mul_comm])

end MolecularGround
