module

public import MolecularGround.Analysis.WordLeibniz
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Field.GeomSum

open scoped BigOperators
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*}

lemma splitWord_sum_length (w : List ι) (a : ℕ → ℝ) :
    ((splitWord w).map (fun p => a p.1.length)).sum =
      ∑ j ∈ Finset.range (w.length+1), (w.length.choose j : ℝ)*a j := by
  induction w generalizing a with
  | nil => simp [splitWord]
  | cons i w ih =>
    simp only [splitWord,List.map_append,List.map_map,List.sum_append,Function.comp_def,List.length_cons]
    rw [ih (fun j => a (j+1)),ih a]
    rw [Finset.sum_range_succ' (n:=w.length+1)]
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
    rw [Finset.sum_range_succ' (f:=fun j => (w.length.choose j : ℝ)*a j)]
    have hz : w.length.choose (w.length+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have he : (∑ j ∈ Finset.range w.length, (w.length.choose (j+1) : ℝ)*a (j+1)) =
        ∑ j ∈ Finset.range (w.length+1), (w.length.choose (j+1) : ℝ)*a (j+1) := by
      rw [Finset.sum_range_succ,hz]
      simp
    rw [he,Nat.choose_zero_right,Nat.cast_one,one_mul,← add_assoc,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.choose_succ_succ,Nat.cast_add]
    ring

lemma choose_factorial_le_pow (n j : ℕ) :
    (n.choose j : ℝ)*(j.factorial : ℝ) ≤ (n : ℝ)^j := by
  have h := Nat.descFactorial_le_pow n j
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm] at h
  exact_mod_cast h

lemma sum_geometric_half (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/2 : ℝ)^j) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1)]
  have h : 0 ≤ (1/2 : ℝ)^n := by positivity
  rw [show (1/2 : ℝ)-1 = -(1/2) by norm_num,div_neg_eq_neg_div]
  rw [show ((1/2 : ℝ)^n-1)/(1/2) = 2*((1/2 : ℝ)^n-1) by ring]
  linarith

end MolecularGround
