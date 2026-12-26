module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Square roots of formal series
-/

open MvPowerSeries

@[expose] public section

namespace MolecularGround

variable {σ K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem mem_span_X_iff [Finite σ] {f : MvPowerSeries σ K} :
    f ∈ Ideal.span (Set.range (X (R := K))) ↔ constantCoeff f = 0 := by
  classical
  constructor
  · intro h
    refine (RingHom.mem_ker (f := constantCoeff)).1 (Ideal.span_le.2 ?_ h)
    rintro _ ⟨l, rfl⟩
    exact constantCoeff_X l
  · intro h
    cases nonempty_fintype σ
    let g : σ → MvPowerSeries σ K := fun l κ =>
      if h : ∃ l, κ l ≠ 0 then if h.choose = l then coeff κ f else 0 else 0
    have h1 : f = ∑ l, g l := MvPowerSeries.ext fun κ => by
      rw [map_sum]
      by_cases hκ : ∃ l, κ l ≠ 0
      · refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => (dite_eq_left hκ).symm)
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      · refine Eq.trans ?_ (Finset.sum_eq_zero fun l _ => dite_eq_right hκ).symm
        rwa [show κ = 0 from Finsupp.ext fun l => not_not.1 fun h => hκ ⟨l, h⟩]
    rw [h1]
    refine Ideal.sum_mem _ fun l _ => ?_
    obtain ⟨z, hz⟩ : X l ∣ g l := X_dvd_iff.2 fun κ hκ => by
      change dite _ _ _ = _
      split_ifs with h2 h3
      · exact absurd (h3 ▸ hκ) h2.choose_spec
      · rfl
      · rfl
    rw [hz]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

/-- A series has an inverse square root if its constant term has one. -/
theorem exists_inv_sqrt [Finite σ] (q : MvPowerSeries σ K) {x : K}
    (hx : x ^ 2 * constantCoeff q = 1) : ∃ χ, χ ^ 2 * q = 1 ∧ constantCoeff χ = x := by
  have hq : constantCoeff q ≠ 0 := right_ne_zero_of_mul_eq_one hx
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  let I : Ideal (MvPowerSeries σ K) := .span (.range X)
  let f : Polynomial (MvPowerSeries σ K) := Polynomial.X ^ 2 - Polynomial.C q⁻¹
  obtain ⟨χ, h2, h3⟩ := HenselianRing.is_henselian (I := I) f
    (Polynomial.monic_X_pow_sub_C _ two_ne_zero) (C x) (mem_span_X_iff.2 (by
      simp [f, eq_inv_of_mul_eq_one_left hx])) (IsUnit.map _ (isUnit_iff_constantCoeff.2 (by
      simp [f, hx0])))
  refine ⟨χ, ?_, ?_⟩
  · have h4 : χ ^ 2 = q⁻¹ := by simpa [f, Polynomial.IsRoot, sub_eq_zero] using h2
    rw [h4, MvPowerSeries.inv_mul_cancel _ hq]
  · simpa [sub_eq_zero] using mem_span_X_iff.1 h3

theorem eq_of_inv_sq {q χ χ' : MvPowerSeries σ K} (h : χ ^ 2 * q = 1) (h' : χ' ^ 2 * q = 1)
    (h0 : constantCoeff χ = constantCoeff χ') : χ = χ' := by
  have h1 : (χ - χ') * ((χ + χ') * q) = 0 := by linear_combination h - h'
  refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right fun h2 => ?_)
  have h3 := congrArg constantCoeff h
  have h4 := congrArg constantCoeff h2
  rw [map_mul, map_pow, map_one] at h3
  rw [map_mul, map_add, ← h0, map_zero, ← two_mul, mul_assoc] at h4
  have h5 := (mul_eq_zero.1 h4).resolve_left two_ne_zero
  rw [pow_two, mul_assoc, h5, mul_zero] at h3
  exact zero_ne_one h3

end MolecularGround
