module
public import MolecularGround.Analysis.WordCombinatorics
open scoped BigOperators
@[expose] public noncomputable section
namespace MolecularGround

lemma weighted_binomial_sum_le (m : ℕ) {C P : ℝ}
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hCP : (m:ℝ)*C ≤ P/2) :
    (∑ j ∈ Finset.range (m+1), (m.choose j : ℝ)*
      (C^j * (j.factorial : ℝ) * P^(m-j))) ≤ 2*P^m := by
  have ht (j : ℕ) (hj : j ∈ Finset.range (m+1)) :
      (m.choose j : ℝ)*(C^j * (j.factorial : ℝ) * P^(m-j)) ≤
        P^m * (1/2:ℝ)^j := by
    have hj' : j ≤ m := by simpa using hj
    calc
      _ = ((m.choose j : ℝ)*(j.factorial : ℝ)) * C^j * P^(m-j) := by ring
      _ ≤ (m:ℝ)^j*C^j*P^(m-j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (choose_factorial_le_pow m j) (pow_nonneg hC _)) (pow_nonneg hP _)
      _ = ((m:ℝ)*C)^j*P^(m-j) := by rw [mul_pow]
      _ ≤ (P/2)^j*P^(m-j) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by positivity) hC) hCP _) (pow_nonneg hP _)
      _ = P^m*(1/2:ℝ)^j := by
        rw [show P/2 = P*(1/2) by ring,mul_pow]
        rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hj']
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), P^m*(1/2:ℝ)^j := Finset.sum_le_sum ht
    _ = P^m*(∑ j ∈ Finset.range (m+1), (1/2:ℝ)^j) := by rw [Finset.mul_sum]
    _ ≤ P^m*2 := mul_le_mul_of_nonneg_left (sum_geometric_half _) (pow_nonneg hP _)
    _ = _ := mul_comm _ _

end MolecularGround
