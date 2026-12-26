module

public import MolecularGround.Analysis.CircleModes
public import MolecularGround.Analysis.NucleiOnLine
public import MolecularGround.Analysis.Rotation

/-!
# Reflections at the planes through an axis

`Frame.axisReflection θ` is the reflection at the plane through `n` that takes the coordinate `ξ` to
`e^{iθ} η`. If all nuclei lie on the line through `n`, then it takes a level to itself
(`IsInLevel.comp_isometry`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

namespace Frame

variable (𝓐 : Frame)

/-- The normal vector of the plane of the reflection. -/
def axisNormal (θ : ℝ) : R3 := -Real.sin (θ / 2) • 𝓐.e + Real.cos (θ / 2) • 𝓐.f

/-- The reflection at a plane through `n`. -/
def axisReflection (θ : ℝ) : R3 ≃ₗᵢ[ℝ] R3 := (ℝ ∙ 𝓐.axisNormal θ)ᗮ.reflection

lemma inner_axisNormal (θ : ℝ) : inner ℝ 𝓐.e (𝓐.axisNormal θ) = -Real.sin (θ / 2) ∧
    inner ℝ 𝓐.f (𝓐.axisNormal θ) = Real.cos (θ / 2) ∧ inner ℝ 𝓐.n (𝓐.axisNormal θ) = 0 := by
  simp only [axisNormal, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    𝓐.norm_e, 𝓐.norm_f, 𝓐.inner_ef, real_inner_comm 𝓐.e 𝓐.f, real_inner_comm 𝓐.e 𝓐.n,
    real_inner_comm 𝓐.f 𝓐.n, 𝓐.inner_en, 𝓐.inner_fn]
  norm_num

lemma axisReflection_apply (θ : ℝ) (y : R3) : 𝓐.axisReflection θ y =
    y - (2 * inner ℝ (𝓐.axisNormal θ) y) • 𝓐.axisNormal θ := by
  have h1 : ‖𝓐.axisNormal θ‖ ^ 2 = 1 := by
    rw [𝓐.norm_sq_eq, (𝓐.inner_axisNormal θ).1, (𝓐.inner_axisNormal θ).2.1,
      (𝓐.inner_axisNormal θ).2.2]
    linear_combination Real.sin_sq_add_cos_sq (θ / 2)
  rw [axisReflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, h1, div_one]
  module

lemma inner_axisReflection (θ : ℝ) (y : R3) :
    inner ℝ 𝓐.e (𝓐.axisReflection θ y) =
      Real.cos θ * inner ℝ 𝓐.e y + Real.sin θ * inner ℝ 𝓐.f y ∧
    inner ℝ 𝓐.f (𝓐.axisReflection θ y) =
      Real.sin θ * inner ℝ 𝓐.e y - Real.cos θ * inner ℝ 𝓐.f y ∧
    inner ℝ 𝓐.n (𝓐.axisReflection θ y) = inner ℝ 𝓐.n y := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, mul_div_cancel₀ θ two_ne_zero]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ θ two_ne_zero]
  have hy : inner ℝ (𝓐.axisNormal θ) y =
      -Real.sin (θ / 2) * inner ℝ 𝓐.e y + Real.cos (θ / 2) * inner ℝ 𝓐.f y := by
    rw [axisNormal, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  obtain ⟨h1, h2, h3⟩ := 𝓐.inner_axisNormal θ
  rw [axisReflection_apply, inner_sub_right, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, h1, h2, h3, hy, hc, hs]
  refine ⟨by ring, ?_, by ring⟩
  linear_combination (-2 * inner ℝ 𝓐.f y) * Real.sin_sq_add_cos_sq (θ / 2)

lemma character_one (θ : ℝ) :
    character 1 θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [character, Int.cast_one, one_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma character_neg_one (θ : ℝ) :
    character (-1) θ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [character, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin, neg_mul, sub_eq_add_neg]

lemma ξ_axisReflection (θ : ℝ) (y : R3) :
    𝓐.ξ (𝓐.axisReflection θ y) = character 1 θ * 𝓐.η y := by
  obtain ⟨h1, h2, -⟩ := 𝓐.inner_axisReflection θ y
  rw [ξ_eq, η_eq, h1, h2, character_one]
  push_cast
  linear_combination (Complex.sin θ * inner ℝ 𝓐.f y : ℂ) * Complex.I_sq

lemma η_axisReflection (θ : ℝ) (y : R3) :
    𝓐.η (𝓐.axisReflection θ y) = character (-1) θ * 𝓐.ξ y := by
  obtain ⟨h1, h2, -⟩ := 𝓐.inner_axisReflection θ y
  rw [ξ_eq, η_eq, h1, h2, character_neg_one]
  push_cast
  linear_combination (Complex.sin θ * inner ℝ 𝓐.f y : ℂ) * Complex.I_sq

lemma t_axisReflection (θ : ℝ) (y : R3) : 𝓐.t (𝓐.axisReflection θ y) = 𝓐.t y := by
  rw [t_eq, t_eq, (𝓐.inner_axisReflection θ y).2.2]

lemma ext_ξ_t {y y' : R3} (h : 𝓐.ξ y = 𝓐.ξ y') (h' : 𝓐.t y = 𝓐.t y') : y = y' := by
  have h1 := 𝓐.eq_smul_of_ξ_eq_zero (y := y - y') (by rw [ξ, linearForm_sub]; exact sub_eq_zero.2 h)
  rw [t_eq, t_eq] at h'
  have h2 : inner ℝ 𝓐.n y = inner ℝ 𝓐.n y' := by exact_mod_cast h'
  rw [inner_sub_right, h2, sub_self, zero_smul] at h1
  exact sub_eq_zero.1 h1

lemma axisReflection_axisReflection (θ φ : ℝ) (y : R3) :
    𝓐.axisReflection θ (𝓐.axisReflection φ y) =
      𝓐.axisReflection (θ - φ) (𝓐.axisReflection 0 y) := by
  refine 𝓐.ext_ξ_t ?_ (by simp only [t_axisReflection])
  simp only [ξ_axisReflection, η_axisReflection]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [sub_eq_add_neg, character_add, character_zero_right, mul_one]
  congr 1
  simp [character]

lemma axisReflection_self (θ : ℝ) (y : R3) : 𝓐.axisReflection θ (𝓐.axisReflection θ y) = y :=
  Submodule.reflection_reflection _ y

lemma axisReflection_periodic (θ : ℝ) (y : R3) :
    𝓐.axisReflection (θ + 2 * Real.pi) y = 𝓐.axisReflection θ y := by
  refine 𝓐.ext_ξ_t ?_ (by simp only [t_axisReflection])
  simp only [ξ_axisReflection, character_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Each point lies in one of the planes. -/
lemma exists_axisReflection_eq (y : R3) : ∃ θ, 𝓐.axisReflection θ y = y := by
  obtain ⟨α, h2⟩ : ∃ α : ℝ, ‖𝓐.ξ y‖ * Complex.exp (α * Complex.I) = 𝓐.ξ y :=
    ⟨_, Complex.norm_mul_exp_arg_mul_I _⟩
  refine ⟨2 * α, 𝓐.ext_ξ_t ?_ (𝓐.t_axisReflection _ _)⟩
  have h1 : 𝓐.η y = starRingEnd ℂ (𝓐.ξ y) := by
    rw [ξ_eq, η_eq]
    simp [sub_eq_add_neg]
  rw [ξ_axisReflection, h1]
  conv_lhs => rw [← h2]
  conv_rhs => rw [← h2]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, character, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma continuous_axisReflection (y : R3) : Continuous fun θ => 𝓐.axisReflection θ y := by
  simp only [axisReflection_apply, axisNormal]
  fun_prop

/-- The points on the axis are fixed. -/
lemma axisReflection_smul_n (θ s : ℝ) : 𝓐.axisReflection θ (s • 𝓐.n) = s • 𝓐.n := by
  rw [axisReflection_apply, real_inner_smul_right, real_inner_comm, (𝓐.inner_axisNormal θ).2.2]
  simp

end Frame

/-- **A level under an isometry that fixes the nuclei.** -/
theorem IsInLevel.comp_isometry {mol : Molecule} {b : ℝ} {u : R3 → ℂ} (hu : IsInLevel mol b u)
    (T : R3 ≃ₗᵢ[ℝ] R3) (hT : ∀ a, T (mol.position a) = mol.position a) :
    IsInLevel mol b fun y => u (T y) := by
  rcases hu with rfl | hu
  · exact .inl rfl
  refine .inr ⟨fun h => hu.ne_zero (funext fun y => ?_), hu.continuous.comp T.continuous,
    hu.memLp.comp_measurePreserving T.measurePreserving, fun η hη => ?_⟩
  · simpa using congrFun h (T.symm y)
  · have h1 := hu.equation _ (hη.comp_isometry T.symm)
    rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h1
    have h2 : mol.potential (T y) = mol.potential y := by
      simp only [Molecule.potential]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← T.dist_map y, hT]
    simp only [Molecule.oneElectron, T.symm_apply_apply, h2,
      laplacian_comp_isometry T.symm hη.smooth]

end MolecularGround
