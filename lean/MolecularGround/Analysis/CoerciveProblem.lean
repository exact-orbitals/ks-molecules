module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Coercive problems on a closed subspace

Let `M` be a bounded operator on a Hilbert space whose form, times one number, is coercive on a
closed subspace `𝒦`. For every `u` there is exactly one `w` in `u + 𝒦` with `⟪φ, M w⟫ = 0` for all
`φ` in `𝒦` (`coerciveSolution`). It is holomorphic in a parameter if `M` and `u` are.
-/

open InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The form of `M`, times `ω`, is coercive on `𝒦`. -/
def IsCoerciveOn (𝒦 : Submodule ℂ H) (ω : ℂ) (M : H →L[ℂ] H) : Prop :=
  ∃ c > 0, ∀ v ∈ 𝒦, c * ‖v‖ ^ 2 ≤ (ω * ⟪v, M v⟫_ℂ).re

variable (𝒦 : Submodule ℂ H) [CompleteSpace 𝒦]

/-- The operator of the form of `M` on `𝒦`. -/
def compression (M : H →L[ℂ] H) : 𝒦 →L[ℂ] 𝒦 := 𝒦.orthogonalProjectionOnto ∘L M ∘L 𝒦.subtypeL

lemma inner_compression (M : H →L[ℂ] H) (v w : 𝒦) :
    ⟪v, compression 𝒦 M w⟫_ℂ = ⟪(v : H), M w⟫_ℂ := by
  rw [Submodule.coe_inner]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v (M w)

lemma isUnit_compression {ω : ℂ} {M : H →L[ℂ] H} (h : IsCoerciveOn 𝒦 ω M) :
    IsUnit (compression 𝒦 M) := by
  obtain ⟨c, hc, h⟩ := h
  have h1 : ∀ v : 𝒦, c * ‖v‖ ^ 2 ≤ ‖ω‖ * ‖⟪v, compression 𝒦 M v⟫_ℂ‖ := fun v => by
    rw [inner_compression, ← norm_mul]
    exact (h v v.2).trans (Complex.re_le_norm _)
  have h2 : ∀ v : 𝒦, c * ‖v‖ ≤ ‖ω‖ * ‖compression 𝒦 M v‖ := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h3 := (h1 v).trans (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
        (norm_nonneg ω))
      refine le_of_mul_le_mul_right ?_ hv0
      nlinarith
  have hc' : 0 ≤ ‖ω‖ / c := by positivity
  have h3 : AntilipschitzWith (‖ω‖ / c).toNNReal (compression 𝒦 M) := by
    refine ContinuousLinearMap.antilipschitz_of_bound _ fun v => ?_
    rw [Real.coe_toNNReal _ hc', div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact h2 v
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, _, h3⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  have h4 : ⟪compression 𝒦 M v, v⟫_ℂ = 0 := hv _ ⟨v, rfl⟩
  have h5 := h1 v
  rw [inner_eq_zero_symm.1 h4, norm_zero, mul_zero] at h5
  have h6 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _)))

/-- The solution `w` in `u + 𝒦` of `⟪φ, M w⟫ = 0` for all `φ` in `𝒦`. -/
def coerciveSolution (M : H →L[ℂ] H) (u : H) : H :=
  u - (Ring.inverse (compression 𝒦 M) (𝒦.orthogonalProjectionOnto (M u)) : 𝒦)

variable {𝒦}

lemma coerciveSolution_sub_mem (M : H →L[ℂ] H) (u : H) : coerciveSolution 𝒦 M u - u ∈ 𝒦 := by
  rw [coerciveSolution, sub_sub_cancel_left]
  exact 𝒦.neg_mem (Submodule.coe_mem _)

lemma inner_coerciveSolution {ω : ℂ} {M : H →L[ℂ] H} (h : IsCoerciveOn 𝒦 ω M) (u : H) {φ : H}
    (hφ : φ ∈ 𝒦) : ⟪φ, M (coerciveSolution 𝒦 M u)⟫_ℂ = 0 := by
  have h1 := inner_compression 𝒦 M ⟨φ, hφ⟩
    (Ring.inverse (compression 𝒦 M) (𝒦.orthogonalProjectionOnto (M u)))
  have h2 : compression 𝒦 M (Ring.inverse (compression 𝒦 M)
      (𝒦.orthogonalProjectionOnto (M u))) = 𝒦.orthogonalProjectionOnto (M u) := by
    change (compression 𝒦 M * Ring.inverse (compression 𝒦 M)) _ = _
    rw [Ring.mul_inverse_cancel _ (isUnit_compression 𝒦 h)]
    rfl
  rw [h2, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h1
  rw [coerciveSolution, map_sub, inner_sub_right, ← h1, sub_self]

lemma eq_coerciveSolution {ω : ℂ} {M : H →L[ℂ] H} (h : IsCoerciveOn 𝒦 ω M) {u w : H}
    (hw : w - u ∈ 𝒦) (h0 : ∀ φ ∈ 𝒦, ⟪φ, M w⟫_ℂ = 0) : w = coerciveSolution 𝒦 M u := by
  obtain ⟨c, hc, h1⟩ := id h
  set v := w - coerciveSolution 𝒦 M u with hv
  have h2 : v ∈ 𝒦 := by
    have := 𝒦.sub_mem hw (coerciveSolution_sub_mem (𝒦 := 𝒦) M u)
    rwa [sub_sub_sub_cancel_right] at this
  have h3 := h1 v h2
  rw [show M v = M w - M (coerciveSolution 𝒦 M u) by rw [hv, map_sub], inner_sub_right, h0 v h2,
    inner_coerciveSolution h u h2, sub_self, mul_zero, Complex.zero_re] at h3
  have h4 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  exact sub_eq_zero.1 (norm_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))))

lemma differentiableAt_ringInverse_comp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [HasSummableGeomSeries R] {f : ℂ → R} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hz : IsUnit (f z)) : DifferentiableAt ℂ (fun s => Ring.inverse (f s)) z :=
  hf.inverse hz

/-- The solution is holomorphic in a parameter if the operator and `u` are. -/
lemma differentiableAt_coerciveSolution {ω z : ℂ} {M : ℂ → H →L[ℂ] H} {u : ℂ → H}
    (h : IsCoerciveOn 𝒦 ω (M z)) (hM : DifferentiableAt ℂ M z) (hu : DifferentiableAt ℂ u z) :
    DifferentiableAt ℂ (fun s => coerciveSolution 𝒦 (M s) (u s)) z := by
  have h1 : DifferentiableAt ℂ (fun s => compression 𝒦 (M s)) z :=
    (differentiableAt_const _).clm_comp (hM.clm_comp (differentiableAt_const _))
  have h2 : DifferentiableAt ℂ (fun s => Ring.inverse (compression 𝒦 (M s))) z :=
    differentiableAt_ringInverse_comp (R := 𝒦 →L[ℂ] 𝒦) h1 (isUnit_compression 𝒦 h)
  exact hu.sub (𝒦.subtypeL.differentiableAt.comp z (h2.clm_apply
    (𝒦.orthogonalProjectionOnto.differentiableAt.comp z (hM.clm_apply hu))))

end MolecularGround
