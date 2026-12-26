module
public import MolecularGround.Analysis.PairLaurentShiftWellDefined
public import MolecularGround.Analysis.LaurentLogCompare
public import MolecularGround.Analysis.LaurentLogFormalKernel
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace LaurentLogSeries

/-- The sole integration constant is the coefficient at the exact
resonant Laurent exponent, and logarithmic degree zero. -/
def resonance (F : LaurentLogSeries ℂ) : ℂ :=
  if F.lower≤0 then F.coeff (-F.lower).toNat 0 else 0

/-- A series with zero derivative is exactly its finite resonance
constant, evaluated with any independent logarithm. -/
theorem evalWithLog_eq_resonance (F : LaurentLogSeries ℂ)
    (hd : ∀ n k,F.derivativeCoeff n k=0) {t : ℝ} (ht : 0<t) (l : ℝ) :
    F.evalWithLog t l=F.resonance := by
  have hn (n k : ℕ) (h : F.lower+(n:ℤ)≠0 ∨ 0<k) : F.coeff n k=0 :=
    F.coeff_zero_of_derivativeCoeff_zero hd n k h
  unfold evalWithLog resonance
  by_cases hF : F.lower≤0
  · rw [if_pos hF]
    let n₀ := (-F.lower).toNat
    have hzero : F.lower+(n₀:ℤ)=0 := by
      dsimp [n₀]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hk (k : ℕ) (hk : k≠0) : (∑' n,t^n • F.coeff n k)=0 := by
      have he : (fun n=>t^n • F.coeff n k)=fun _ : ℕ=>0 := by
        funext n
        rw [hn n k (Or.inr (Nat.pos_of_ne_zero hk)),smul_zero]
      rw [he,tsum_zero]
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero,one_smul,tsum_eq_single n₀]
      · rw [smul_smul,←zpow_natCast,←zpow_add₀ ht.ne',hzero,zpow_zero,one_smul]
      · intro n hne
        rw [hn n 0 (Or.inl (by omega)),smul_zero]
    · intro k hk' hne
      rw [hk k hne,smul_zero]
    · simp
  · rw [if_neg hF]
    have hz (k : ℕ) : (∑' n,t^n • F.coeff n k)=0 := by
      have he : (fun n=>t^n • F.coeff n k)=fun _ : ℕ=>0 := by
        funext n
        rw [hn n k (Or.inl (by omega)),smul_zero]
      rw [he,tsum_zero]
    simp only [hz,smul_zero,Finset.sum_const_zero]

end LaurentLogSeries
end MolecularGround
