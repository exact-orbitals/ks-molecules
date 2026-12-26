module

public import MolecularGround.Analysis.CommonField
public import MolecularGround.Analysis.SquareRoots
public import MolecularGround.Analysis.LogSeries
public import MolecularGround.Analysis.RayGeometry
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Laurent series at a root

At a root the parameter of the ray is `w = σ²`. Every polynomial in `w` has a square root among the
Laurent series in `σ`.
-/

open HahnSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

theorem coeff_shiftDeriv_zero (α : ℂ) (e : ℤ) (f : ℂ⸨X⸩) (k : ℤ) :
    (shiftDeriv (0 : Derivation ℂ ℂ ℂ) α e f).coeff (k + e) = α * k * f.coeff k := by
  rw [coeff_shiftDeriv, zero_apply, add_zero, smul_eq_mul]

theorem shiftDeriv_zero_single (α : ℂ) (e k : ℤ) (c : ℂ) :
    shiftDeriv (0 : Derivation ℂ ℂ ℂ) α e (single k c) = single (k + e) (α * k * c) := by
  refine HahnSeries.ext (funext fun n => ?_)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + e := ⟨n - e, by ring⟩
  rw [coeff_shiftDeriv_zero]
  rcases eq_or_ne m k with rfl | h
  · rw [coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne h, coeff_single_of_ne (by simpa using h), mul_zero]

theorem shiftDeriv_zero_algebraMap (α : ℂ) (e : ℤ) (c : ℂ) :
    shiftDeriv (0 : Derivation ℂ ℂ ℂ) α e (algebraMap ℂ _ c) = 0 := by
  have h := shiftDeriv_zero_single α e 0 c
  rw [Int.cast_zero, mul_zero, zero_mul, single_eq_zero] at h
  rw [algebraMap_laurent]
  exact h

theorem polyMap_C (c : ℂ) : polyMap (HahnSeries.C c) = HahnSeries.C (Polynomial.C c) := by
  refine HahnSeries.ext (funext fun k => ?_)
  rw [polyMap, coeff_laurentMap, HahnSeries.C_apply, HahnSeries.C_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
  · rw [HahnSeries.coeff_single_of_ne hk, HahnSeries.coeff_single_of_ne hk, map_zero]

/-- The derivations respect the inclusion of the series without logarithms. -/
theorem shiftDeriv_polyMap_mul (α : ℂ) (e : ℤ) (f : ℂ⸨X⸩) (m : (Polynomial ℂ)⸨X⸩) :
    shiftDeriv logDerivation α e (polyMap f * m) =
      polyMap (shiftDeriv (0 : Derivation ℂ ℂ ℂ) α e f) * m +
        polyMap f * shiftDeriv logDerivation α e m := by
  have h : shiftDeriv logDerivation α e (polyMap f) =
      polyMap (shiftDeriv (0 : Derivation ℂ ℂ ℂ) α e f) := by
    refine HahnSeries.ext (funext fun n => ?_)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + e := ⟨n - e, by ring⟩
    rw [coeff_shiftDeriv, polyMap, coeff_laurentMap, coeff_laurentMap]
    rw [coeff_shiftDeriv_zero]
    change _ + Polynomial.derivative (Polynomial.C _) = _
    rw [Polynomial.derivative_C, add_zero, Polynomial.smul_C, smul_eq_mul]
  rw [shiftDeriv_mul, h, add_comm, mul_comm (polyMap _) m]

/-- The parameter `w = σ²` at the root. -/
def rootParam : ℂ⸨X⸩ := single 2 1

/-- **Square roots of polynomials in `σ²`.** -/
theorem exists_root_sqrt {p : Polynomial ℂ} (hp : p ≠ 0) : ∃ (m : ℕ) (χ : PowerSeries ℂ),
    Polynomial.X ^ m ∣ p ∧
      (single (-m : ℤ) 1 * ofPowerSeries ℤ ℂ χ) ^ 2 * Polynomial.aeval rootParam p = 1 := by
  obtain ⟨v, h1, h2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [map_zero, sub_zero] at h1 h2
  generalize Polynomial.rootMultiplicity 0 p = m at h1
  have h3 : ∀ q : Polynomial ℂ, Polynomial.aeval rootParam q =
      ofPowerSeries ℤ ℂ (Polynomial.expand ℂ 2 q : PowerSeries ℂ) := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Polynomial.coe_add]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.expand_monomial, algebraMap_laurent, rootParam,
        single_pow, one_pow, Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, map_mul,
        ofPowerSeries_C, ofPowerSeries_X_pow]
      simp
  have h4 : v.coeff 0 ≠ 0 := fun h => h2 (Polynomial.X_dvd_iff.2 h)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (v.coeff 0)⁻¹ two_pos
  obtain ⟨χ, h5, -⟩ := exists_inv_sqrt (Polynomial.expand ℂ 2 v : PowerSeries ℂ) (x := x) (by
    have h6 : MvPowerSeries.constantCoeff (Polynomial.expand ℂ 2 v : PowerSeries ℂ) =
        v.coeff 0 := by
      change PowerSeries.constantCoeff _ = _
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_expand two_pos]
      simp
    rw [hx, h6, inv_mul_cancel₀ h4])
  refine ⟨m, χ, ⟨v, h1⟩, ?_⟩
  have h6 := congrArg (ofPowerSeries ℤ ℂ) h5
  rw [map_mul, map_pow, map_one, ← h3] at h6
  have h7 : (single (-m : ℤ) (1 : ℂ)) ^ 2 * rootParam ^ m = 1 := by
    rw [rootParam, single_pow, single_pow, single_mul_single]
    simp [mul_comm]
  rw [h1, map_mul, map_pow, Polynomial.aeval_X]
  linear_combination (single (-m : ℤ) (1 : ℂ)) ^ 2 * rootParam ^ m * h6 + h7

end MolecularGround
