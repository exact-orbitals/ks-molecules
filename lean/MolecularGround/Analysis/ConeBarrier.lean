module

public import MolecularGround.Analysis.ConeGeometry

/-!
# A barrier at the edge of a cone

`coneBarrier κ ν` is a smooth function of the directions times `|X|`. It is zero near the direction
`ν` and `|X|` away from it. Where the cutoff to the cone about `ν` is not constant, the exponent
`D|X| - δ coneBarrier κ ν X` is smaller than `(D - δ')|X|`, up to a constant and an exponential
weight in the electrons that stay (`barrier_exponent_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

section Barrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : ℝ} {ν X : E}

/-- The function `|X|` away from the direction `ν`, and zero near this direction. -/
def coneBarrier (κ : ℝ) (ν X : E) : ℝ :=
  ‖X‖ * Real.smoothTransition ((1 - ⟪ν, X⟫_ℝ * ‖X‖⁻¹) * (κ / 8)⁻¹ - 1)

lemma coneBarrier_nonneg (κ : ℝ) (ν X : E) : 0 ≤ coneBarrier κ ν X :=
  mul_nonneg (norm_nonneg _) (Real.smoothTransition.nonneg _)

lemma contDiffOn_coneBarrier (κ : ℝ) (ν : E) : ContDiffOn ℝ ∞ (coneBarrier κ ν) {0}ᶜ :=
  fun X hX => ((contDiffAt_norm ℝ hX).mul (Real.smoothTransition.contDiff.contDiffAt.comp X
    (((contDiffAt_const.sub ((contDiffAt_const.inner ℝ contDiffAt_id).mul
      ((contDiffAt_norm ℝ hX).inv (norm_ne_zero_iff.2 hX)))).mul contDiffAt_const).sub
        contDiffAt_const))).contDiffWithinAt

lemma coneBarrier_smul (κ : ℝ) (ν : E) {t : ℝ} (ht : 0 < t) (X : E) :
    coneBarrier κ ν (t • X) = t * coneBarrier κ ν X := by
  have h1 : t * ⟪ν, X⟫_ℝ * (t * ‖X‖)⁻¹ = ⟪ν, X⟫_ℝ * ‖X‖⁻¹ := by
    rw [mul_inv]
    field_simp
  rw [coneBarrier, coneBarrier, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right, h1,
    mul_assoc]

lemma coneBarrier_eq_zero (hκ : 0 < κ) (hX : (1 - κ / 8) * ‖X‖ ≤ ⟪ν, X⟫_ℝ) :
    coneBarrier κ ν X = 0 := by
  rcases eq_or_ne X 0 with rfl | h
  · simp [coneBarrier]
  have hr : 0 < ‖X‖ := norm_pos_iff.2 h
  rw [coneBarrier, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, ← div_eq_mul_inv, div_le_one (by positivity), ← div_eq_mul_inv, sub_le_comm,
    le_div_iff₀ hr]
  exact hX

lemma coneBarrier_eq_norm (hκ : 0 < κ) (hX : ⟪ν, X⟫_ℝ ≤ (1 - κ / 4) * ‖X‖) :
    coneBarrier κ ν X = ‖X‖ := by
  rcases eq_or_ne X 0 with rfl | h
  · simp [coneBarrier]
  have hr : 0 < ‖X‖ := norm_pos_iff.2 h
  rw [coneBarrier, Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_sub_iff_add_le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_mul_inv,
    le_sub_comm, div_le_iff₀ hr]
  linarith

end Barrier

variable {n m q : ℕ} {e : Division n m q} {ν : Config m} {κ R : ℝ} {x : Config n}

/-- **The exponent where the cutoff is not constant.** -/
lemma barrier_exponent_le (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) {D δ δ' b : ℝ} (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (hδD : δ' ≤ D) (hδ' : δ' ≤ δ) (hb : 0 ≤ b) (hδb : δ' ≤ b * (κ / 8))
    (hx : x ∉ coneInterior e ν κ R) :
    D * ‖e.leaving x‖ - δ * coneBarrier κ ν (e.leaving x) ≤
      D * (2 * |R|) + ((D - δ') * ‖e.leaving x‖ + b * ‖e.staying x‖) := by
  have hr := norm_nonneg (e.leaving x)
  have hs := norm_nonneg (e.staying x)
  have h0 := mul_nonneg hδ (coneBarrier_nonneg κ ν (e.leaving x))
  have hR := mul_nonneg hD (by positivity : 0 ≤ 2 * |R|)
  have hbs : 0 ≤ b * ‖e.staying x‖ := by positivity
  have hDr : 0 ≤ (D - δ') * ‖e.leaving x‖ := mul_nonneg (by linarith) hr
  by_cases h2 : ‖x‖ ≤ 2 * R
  · have h3 := mul_le_mul_of_nonneg_left (((norm_leaving_le e x).trans h2).trans
      (mul_le_mul_of_nonneg_left (le_abs_self R) zero_le_two)) hD
    linarith
  have h3 : ⟪ν, e.leaving x⟫_ℝ ≤ (1 - κ / 2) * ‖x‖ := by
    by_contra h
    exact hx ⟨not_le.1 h2, not_le.1 h⟩
  have h5 : ⟪ν, e.leaving x⟫_ℝ ≤ (1 - κ / 2) * (‖e.leaving x‖ + ‖e.staying x‖) :=
    h3.trans (mul_le_mul_of_nonneg_left (e.norm_le_add x) (by linarith))
  rcases le_total ‖e.staying x‖ (κ / 8 * ‖e.leaving x‖) with h6 | h6
  · have h7 : ⟪ν, e.leaving x⟫_ℝ ≤ (1 - κ / 4) * ‖e.leaving x‖ := by
      have h8 : (1 - κ / 2) * ‖e.staying x‖ ≤ 1 * (κ / 8 * ‖e.leaving x‖) :=
        mul_le_mul (by linarith) h6 hs zero_le_one
      have h9 : 0 ≤ κ / 8 * ‖e.leaving x‖ := by positivity
      linarith
    rw [coneBarrier_eq_norm hκ h7]
    have := mul_le_mul_of_nonneg_right hδ' hr
    linarith
  · have h7 := mul_le_mul_of_nonneg_left h6 hb
    have h8 := mul_le_mul_of_nonneg_right hδb hr
    linarith

end MolecularGround
