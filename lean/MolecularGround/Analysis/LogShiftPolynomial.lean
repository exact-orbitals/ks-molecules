module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A polynomial in a difference

A polynomial in `l - λ` is a polynomial in `l` and `λ` of the same total degree.
-/

open scoped BigOperators
@[expose] public noncomputable section
namespace MolecularGround

/-- A polynomial in `l - λ` as a polynomial in `l` and `λ`. -/
lemma sum_shift_polynomial (N : ℕ) (a : ℕ → ℂ) (l lam : ℂ) :
    (∑ k ∈ Finset.range N, (l-lam)^k*a k) =
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        l^p*lam^q*(if p+q<N then (-1)^(p+(p+q))*(Nat.choose (p+q) p:ℂ)*a (p+q) else 0) := by
  classical
  let T := fun k p q : ℕ =>
    if p+q=k then (-1:ℂ)^(p+k)*l^p*lam^q*(Nat.choose k p:ℂ)*a k else 0
  have hk (k : ℕ) (hk : k ∈ Finset.range N) :
      (l-lam)^k*a k = ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, T k p q := by
    rw [sub_pow,Finset.sum_mul]
    have hkN := Finset.mem_range.1 hk
    have hsub : Finset.range (k+1) ⊆ Finset.range N := Finset.range_mono (by omega)
    calc
      _ = ∑ p ∈ Finset.range (k+1), ∑ q ∈ Finset.range N, T k p q := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_range.1 hp
        have hq : k-p ∈ Finset.range N := Finset.mem_range.2 (by omega)
        rw [Finset.sum_eq_single_of_mem (k-p) hq]
        · simp [T,show p+(k-p)=k by omega]
        · intro q hq hne
          simp only [T,if_neg (show ¬p+q=k by omega)]
      _ = _ := Finset.sum_subset hsub (fun p hp hpn => by
        apply Finset.sum_eq_zero
        intro q hq
        have hpk : ¬p < k+1 := fun h => hpn (Finset.mem_range.2 h)
        simp [T,show ¬p+q=k by omega])
  rw [Finset.sum_congr rfl hk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : p+q<N
  · rw [Finset.sum_eq_single_of_mem (p+q) (Finset.mem_range.2 h)]
    · simp [T,h]; ring
    · intro k hk hne
      simp [T,Ne.symm hne]
  · rw [if_neg h,mul_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.1 hk
    simp [T,show ¬p+q=k by omega]

end MolecularGround
