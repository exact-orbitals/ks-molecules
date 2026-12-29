module

public import MolecularGround.Fractional.TrimerAngularReflectionBarrier
public import MolecularGround.Fractional.TrimerAngularReflectionInvariant

/-! Compact chord half-caps in the centered spatial coordinates. -/

open Filter Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Continuous extension of the carrier's unit direction from its exterior
region. The extension equals the actual direction on every comparison shell. -/
def exteriorDirection (D : ℝ) (x : R3) : R3 := (max (D ^ 2) ‖x‖)⁻¹ • x

def exteriorInverseRadius (D : ℝ) (x : R3) : ℝ := D ^ 2 / max (D ^ 2) ‖x‖

def exteriorChordHeight (D : ℝ) (normal : R3) (x : R3) : ℝ :=
  D * ⟪normal, exteriorDirection D x⟫_ℝ

def exteriorChordSquared (D : ℝ) (mid : R3) (x : R3) : ℝ :=
  2 * D ^ 2 * (1 - ⟪mid, exteriorDirection D x⟫_ℝ)

theorem exteriorDirection_continuous {D : ℝ} (hD : D ≠ 0) : Continuous (exteriorDirection D) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ =>
    ((sq_pos_of_ne_zero hD).trans_le (le_max_left _ _)).ne').smul continuous_id

theorem exteriorInverseRadius_continuous {D : ℝ} (hD : D ≠ 0) :
    Continuous (exteriorInverseRadius D) :=
  continuous_const.div (continuous_const.max continuous_norm) fun _ =>
    ((sq_pos_of_ne_zero hD).trans_le (le_max_left _ _)).ne'

theorem exteriorChordHeight_continuous {D : ℝ} (hD : D ≠ 0) (n : R3) :
    Continuous (exteriorChordHeight D n) :=
  continuous_const.mul (continuous_const.inner (exteriorDirection_continuous hD))

theorem exteriorChordSquared_continuous {D : ℝ} (hD : D ≠ 0) (m : R3) :
    Continuous (exteriorChordSquared D m) :=
  continuous_const.mul (continuous_const.sub (continuous_const.inner (exteriorDirection_continuous hD)))

/-- The four inequalities give the mirror, the chord cap, and the two
inverse-radius faces. All points are off the centroid. -/
def carrierHalfShell (D δ : ℝ) (n m : R3) : Set R3 :=
  {x | D ^ 2 ≤ ‖x‖ ∧ ‖x‖ ≤ D ^ 2 / δ ∧
    0 ≤ exteriorChordHeight D n x ∧ exteriorChordSquared D m x ≤ 1}

theorem carrierHalfShell_compact {D : ℝ} (hD : D ≠ 0) (δ : ℝ) (n m : R3) :
    IsCompact (carrierHalfShell D δ n m) := by
  apply (isCompact_closedBall (0 : R3) (D ^ 2 / δ)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const (exteriorChordHeight_continuous hD n)).inter
          (isClosed_le (exteriorChordSquared_continuous hD m) continuous_const)))
  · exact fun x hx => mem_closedBall_zero_iff.mpr hx.2.1

theorem carrierHalfShell_strict_mem_interior {D : ℝ} (hD : D ≠ 0) {δ : ℝ} {n m x : R3}
    (hL : D ^ 2 < ‖x‖) (hU : ‖x‖ < D ^ 2 / δ)
    (hs : 0 < exteriorChordHeight D n x) (hq : exteriorChordSquared D m x < 1) :
    x ∈ interior (carrierHalfShell D δ n m) := by
  let U := {x : R3 | D ^ 2 < ‖x‖ ∧ ‖x‖ < D ^ 2 / δ ∧
    0 < exteriorChordHeight D n x ∧ exteriorChordSquared D m x < 1}
  have hOpen : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (exteriorChordHeight_continuous hD n)).inter
        (isOpen_lt (exteriorChordSquared_continuous hD m) continuous_const)))
  have hSub : U ⊆ carrierHalfShell D δ n m := fun _ hy =>
    ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩
  exact interior_maximal hSub hOpen ⟨hL, hU, hs, hq⟩

/-- Exact boundary alternatives in terms of the scaled inverse radius,
rather than a boundary point at infinity. -/
theorem carrierHalfShell_boundary {D δ : ℝ} (hD : D ≠ 0) (hδ : 0 < δ)
    {n m x : R3} (hx : x ∈ carrierHalfShell D δ n m)
    (hn : x ∉ interior (carrierHalfShell D δ n m)) :
    exteriorChordHeight D n x = 0 ∨ exteriorChordSquared D m x = 1 ∨
      exteriorInverseRadius D x = 1 ∨ exteriorInverseRadius D x = δ := by
  have hMax : max (D ^ 2) ‖x‖ = ‖x‖ := max_eq_right hx.1
  have hPos : 0 < ‖x‖ := (sq_pos_of_ne_zero hD).trans_le hx.1
  by_cases hL : D ^ 2 < ‖x‖
  · by_cases hU : ‖x‖ < D ^ 2 / δ
    · by_cases hs : 0 < exteriorChordHeight D n x
      · have hq : exteriorChordSquared D m x = 1 :=
          hx.2.2.2.antisymm (le_of_not_gt fun h => hn
            (carrierHalfShell_strict_mem_interior hD hL hU hs h))
        exact Or.inr (Or.inl hq)
      · exact Or.inl ((le_of_not_gt hs).antisymm hx.2.2.1)
    · have hE : ‖x‖ = D ^ 2 / δ := hx.2.1.antisymm (le_of_not_gt hU)
      right; right; right
      rw [exteriorInverseRadius, hMax, hE]
      field_simp [hD, hδ.ne']
  · have hE : D ^ 2 = ‖x‖ := hx.1.antisymm (le_of_not_gt hL)
    right; right; left
    rw [exteriorInverseRadius, hMax, hE, div_self hPos.ne']

/-- The positive chart direction is unit length and the compact shell
really lies in the truncated strip `δ ≤ Y ≤ 1`. -/
theorem carrierHalfShell_radial {D δ : ℝ} (hD : D ≠ 0) (hδ : 0 < δ)
    {n m x : R3} (hx : x ∈ carrierHalfShell D δ n m) :
    0 < ‖x‖ ∧ ‖exteriorDirection D x‖ = 1 ∧
      exteriorInverseRadius D x ∈ Icc δ 1 := by
  have hPos : 0 < ‖x‖ := (sq_pos_of_ne_zero hD).trans_le hx.1
  have hMax : max (D ^ 2) ‖x‖ = ‖x‖ := max_eq_right hx.1
  refine ⟨hPos, ?_, ?_⟩
  · rw [exteriorDirection, hMax, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le),
      inv_mul_cancel₀ hPos.ne']
  · rw [exteriorInverseRadius, hMax]
    exact ⟨(le_div_iff₀ hPos).mpr (by
      have H := (le_div_iff₀ hδ).mp hx.2.1
      simpa only [mul_comm δ] using H),
      (div_le_one hPos).mpr hx.1⟩

end MolecularGround.Fractional.ReciprocalCrossing
