module

public import MolecularGround.Analysis.LocalH1

/-!
# Occupied orbitals are bounded by the density

If `ρ = ∑ᵢ nᵢ φᵢ²`, then `φᵢ² ≤ ρ / nᵢ` for every occupied orbital. So the occupied orbitals of a
continuous density are bounded on compact sets.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace MolecularGround

namespace DensityMatrix.HasDensity

variable {N : ℕ} {ρ : R3 → ℝ} {γ : DensityMatrix ℝ N} {i : ℕ}

/-- An occupied orbital is bounded by a multiple of `√ρ`. -/
lemma orbital_sq_le (h : γ.HasDensity ρ) (hi : γ.occupation i ≠ 0) :
    ∀ᵐ x, γ.orbital i x ^ 2 ≤ (γ.occupation i)⁻¹ * ρ x := by
  have h0 : 0 < γ.occupation i := (γ.occupation_nonneg i).lt_of_ne' hi
  filter_upwards [h] with x hx
  rw [le_inv_mul_iff₀ h0]
  have h1 := le_hasSum hx i fun j _ => mul_nonneg (γ.occupation_nonneg j) (sq_nonneg _)
  simpa only [Real.norm_eq_abs, sq_abs] using h1

/-- The occupied orbitals of a continuous density are bounded on compact sets. -/
lemma locallyMemLp_orbital (h : γ.HasDensity ρ) (hρ : Continuous ρ) (hi : γ.occupation i ≠ 0) :
    LocallyMemLp Set.univ (γ.orbital i) ∞ := fun K _ hK => by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  refine MemLp.of_bound (γ.memLp i hi).aestronglyMeasurable.restrict
    √((γ.occupation i)⁻¹ * C) ((ae_restrict_iff' hK.measurableSet).2 ?_)
  filter_upwards [h.orbital_sq_le hi] with x hx hxK
  exact Real.abs_le_sqrt (hx.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x hxK))
    (inv_nonneg.2 (γ.occupation_nonneg i))))

end DensityMatrix.HasDensity

end MolecularGround
