module

public import MolecularGround.Fractional.TrimerStatements

/-!
# Canonical centered coordinates for a labeled equilateral trimer
-/

open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- Vertex coordinates used by the crossing channel. The first site lies
on the positive first axis, and the next two have opposite second coordinates. -/
def centeredVertices (D : ℝ) : Fin 3 → R3 :=
  ![WithLp.toLp 2 ![D / Real.sqrt 3, 0, 0],
    WithLp.toLp 2 ![-D / (2 * Real.sqrt 3), D / 2, 0],
    WithLp.toLp 2 ![-D / (2 * Real.sqrt 3), -D / 2, 0]]

/-- The ordered vertices are the affine isometric image of the canonical
coordinates. The translation is their centroid. -/
theorem exists_centeredFrame (hD : 0 < D) :
    ∃ L : R3 ≃ₗᵢ[ℝ] R3, ∀ i : Fin 3,
      g.position i = (1 / 3 : ℝ) • (g.position 0 + g.position 1 + g.position 2) +
        L (centeredVertices D i) := by
  let u := g.position 1 - g.position 0
  let v := g.position 2 - g.position 0
  have hu : ‖u‖ = D := (dist_eq_norm ..).symm.trans (g.equilateral 1 0 (by decide))
  have hv : ‖v‖ = D := (dist_eq_norm ..).symm.trans (g.equilateral 2 0 (by decide))
  have hUV : ‖u - v‖ = D := by
    have h : u - v = g.position 1 - g.position 2 := by dsimp only [u, v]; abel
    rw [h, ← dist_eq_norm]
    exact g.equilateral 1 2 (by decide)
  have hInn : ⟪u, v⟫_ℝ = D ^ 2 / 2 := by
    have h := norm_sub_sq_real u v
    rw [hu, hv, hUV] at h
    linarith
  have hPlus : ‖u + v‖ ^ 2 = 3 * D ^ 2 := by
    rw [norm_add_sq_real, hu, hv, hInn]
    ring
  have hPerp : ⟪u + v, u - v⟫_ℝ = 0 := by
    calc
      _ = (⟪u, u⟫_ℝ - ⟪u, v⟫_ℝ) + (⟪v, u⟫_ℝ - ⟪v, v⟫_ℝ) := by
        simp only [inner_add_left, inner_sub_right]
        ring
      _ = 0 := by
        rw [real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
        ring
  let a := -(Real.sqrt 3 * D)⁻¹
  let X := a • (u + v)
  let Y := D⁻¹ • (u - v)
  have hS : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hS₂ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hP : 0 < Real.sqrt 3 * D := mul_pos hS hD
  have hPlus' : ‖u + v‖ = Real.sqrt 3 * D := by
    have hs : ‖u + v‖ ^ 2 = (Real.sqrt 3 * D) ^ 2 := by rw [mul_pow, hS₂, hPlus]
    nlinarith [norm_nonneg (u + v)]
  have hX : ‖X‖ = 1 := by
    simp only [X, a, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hP, hPlus']
    exact inv_mul_cancel₀ hP.ne'
  have hY : ‖Y‖ = 1 := by
    simp only [Y, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD, hUV]
    exact inv_mul_cancel₀ hD.ne'
  have hXY : ⟪X, Y⟫_ℝ = 0 := by
    change ⟪a • (u + v), D⁻¹ • (u - v)⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, hPerp, mul_zero, mul_zero]
  have hYX : ⟪Y, X⟫_ℝ = 0 := (real_inner_comm ..).trans hXY
  let E : Fin 3 → R3 := ![X, Y, 0]
  let S : Set (Fin 3) := {0, 1}
  have hE : Orthonormal ℝ (S.domRestrict E) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 0 ∨ i = 1 := by simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using hi
    have hj' : j = 0 ∨ j = 1 := by simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp [E, Set.domRestrict, hX, hY, hXY, hYX]
  obtain ⟨b, hb⟩ := hE.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ R3 = Fintype.card (Fin 3))
  refine ⟨b.repr.symm, ?_⟩
  have hb0 : b 0 = X := hb 0 (by simp [S])
  have hb1 : b 1 = Y := hb 1 (by simp [S])
  have hLinear (x y : ℝ) : b.repr.symm (WithLp.toLp 2 ![x, y, 0]) = x • X + y • Y := by
    have hx : WithLp.toLp 2 ![x, y, (0 : ℝ)] =
        x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
      ext j
      fin_cases j <;> simp [EuclideanSpace.single]
    rw [hx, map_add, map_smul, map_smul, b.repr_symm_single, b.repr_symm_single, hb0, hb1]
  have hα : (D / Real.sqrt 3) * a = -(1 / 3) := by
    dsimp only [a]
    field_simp [hD.ne', hS.ne']
    nlinarith only [hS₂]
  have hβ : (-D / (2 * Real.sqrt 3)) * a = 1 / 6 := by
    have h : -D / (2 * Real.sqrt 3) = -(1 / 2) * (D / Real.sqrt 3) := by ring
    rw [h, mul_assoc, hα]
    norm_num
  have hγ : (D / 2) * D⁻¹ = 1 / 2 := by field_simp [hD.ne']
  have hδ : (-D / 2) * D⁻¹ = -(1 / 2) := by
    rw [neg_div, neg_mul, hγ]
  intro i
  let z := (1 / 3 : ℝ) • (g.position 0 + g.position 1 + g.position 2)
  fin_cases i
  · change g.position 0 = z + b.repr.symm (WithLp.toLp 2 ![D / Real.sqrt 3, 0, 0])
    rw [hLinear, zero_smul, add_zero]
    simp only [X, smul_smul, hα, z, u, v]
    module
  · change g.position 1 = z + b.repr.symm (WithLp.toLp 2 ![-D / (2 * Real.sqrt 3), D / 2, 0])
    rw [hLinear]
    simp only [X, Y, smul_smul, hβ, hγ, z, u, v]
    module
  · change g.position 2 = z + b.repr.symm (WithLp.toLp 2 ![-D / (2 * Real.sqrt 3), -D / 2, 0])
    rw [hLinear]
    simp only [X, Y, smul_smul, hβ, hδ, z, u, v]
    module

end MolecularGround.Fractional.EquilateralTrimer
