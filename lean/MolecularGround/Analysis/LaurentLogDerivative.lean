module
public import MolecularGround.Analysis.LaurentLogUniqueness
open Filter Topology
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace LaurentLogSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Formal differentiation: the endpoint power drops by one, and the
logarithmic derivative lowers its degree by one. -/
def derivativeCoeff (F : LaurentLogSeries E) (n k : ℕ) : E :=
  (((F.lower+(n:ℤ)):ℤ):ℝ) • F.coeff n k + (k+1:ℝ) • F.coeff n (k+1)

def derivativeSeries (F : LaurentLogSeries E) : LaurentLogSeries E where
  lower := F.lower-1
  logDegree := F.logDegree
  coeff := F.derivativeCoeff
  log_zero := by
    intro n k hk
    simp [derivativeCoeff,F.log_zero n k hk,F.log_zero n (k+1) (by omega)]
  geometric := by
    obtain ⟨C,hC,B,hB,h⟩ := F.geometric
    let K := |(F.lower:ℝ)|+(F.logDegree:ℝ)+2
    have hK : 0≤K := by positivity
    refine ⟨C*K,by positivity,2*B,by positivity,fun n k=>?_⟩
    have hN : (n+1:ℝ)≤(2:ℝ)^n := by
      have hnat : n+1≤(2:ℕ)^n := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ]; omega
      exact_mod_cast hnat
    have h2 : (1:ℝ)≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
    by_cases hk : k≤F.logDegree
    · unfold derivativeCoeff
      calc
        _ ≤ ‖((((F.lower+(n:ℤ)):ℤ):ℝ)) • F.coeff n k‖+‖(k+1:ℝ) • F.coeff n (k+1)‖ := norm_add_le _ _
        _ ≤ (|(F.lower:ℝ)|+(n:ℝ))*(C*B^n) + (F.logDegree+1:ℝ)*(C*B^n) := by
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Int.cast_add,Int.cast_natCast,
            abs_of_nonneg (by positivity : 0≤(k+1:ℝ))]
          apply add_le_add
          · apply mul_le_mul ((abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (by positivity : 0≤(n:ℝ))])) (h n k) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hk) (h n (k+1)) (norm_nonneg _) (by positivity)
        _ ≤ (C*B^n)*(K*(2:ℝ)^n) := by
          have hnk : |(F.lower:ℝ)|+(n:ℝ)+(F.logDegree+1:ℝ)≤K*(2:ℝ)^n := by
            dsimp [K]
            nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (F.lower:ℝ)),
              mul_le_mul_of_nonneg_left h2 (show 0≤(F.logDegree:ℝ) by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hnk (show 0≤C*B^n by positivity)]
        _ = _ := by rw [mul_pow]; ring
    · rw [derivativeCoeff,F.log_zero n k (lt_of_not_ge hk),
        F.log_zero n (k+1) (by omega)]
      simp; positivity

lemma logLaurent_hasDerivAt (m : ℤ) (k : ℕ) (lam : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun x : ℝ => x^m*(Real.log x+lam)^k)
      (x^(m-1)*((m:ℝ)*(Real.log x+lam)^k+(k:ℝ)*(Real.log x+lam)^(k-1))) x := by
  have hp := hasDerivAt_zpow m x (Or.inl hx.ne')
  have hl := (Real.hasDerivAt_log hx.ne').add_const lam
  convert hp.fun_mul (hl.pow k) using 1
  simp only [Pi.pow_apply]
  have hpow : x^m*x⁻¹=x^(m-1) := by
    rw [show m-1=m+(-1) by omega,zpow_add₀ hx.ne',zpow_neg_one]
  calc
    _ = x^(m-1)*((m:ℝ)*(Real.log x+lam)^k) +
        (x^m*x⁻¹)*((k:ℝ)*(Real.log x+lam)^(k-1)) := by rw [hpow]; ring
    _ = _ := by ring

/-- A translated-log Laurent term. -/
def termShift (F : LaurentLogSeries E) (lam : ℝ) (n : ℕ) (x : ℝ) : E :=
  ∑ k∈Finset.range (F.logDegree+1), (x^(F.lower+(n:ℤ))*(Real.log x+lam)^k) • F.coeff n k

lemma termShift_hasDerivAt (F : LaurentLogSeries E) (lam : ℝ) (n : ℕ)
    {x : ℝ} (hx : 0<x) :
    HasDerivAt (F.termShift lam n) (F.derivativeSeries.termShift lam n x) x := by
  unfold termShift
  have h := HasDerivAt.fun_sum (u:=Finset.range (F.logDegree+1))
    (fun k _ => (logLaurent_hasDerivAt (F.lower+(n:ℤ)) k lam hx).smul_const (F.coeff n k))
  refine h.congr_deriv ?_
  simp only [derivativeSeries,derivativeCoeff,smul_add,smul_smul,Finset.sum_add_distrib,mul_add,add_smul]
  rw [show F.lower-1+(n:ℤ)=F.lower+(n:ℤ)-1 by ring]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    congr 1
    ring
  · -- k=0 contributes zero to differentiating the log power.
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_smul,add_zero,zero_add]
    rw [Finset.sum_range_succ]
    rw [F.log_zero n (F.logDegree+1) (Nat.lt_succ_self _),smul_zero,add_zero]
    rw [Finset.sum_range_succ (f:=fun k=>(x^(F.lower+(n:ℤ)-1)*(Real.log x+lam)^k*1) • F.coeff n (k+1))]
    rw [F.log_zero n (F.logDegree+1) (Nat.lt_succ_self _),smul_zero,add_zero,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [←add_smul]
    congr 1
    rw [Nat.add_sub_cancel,Nat.cast_succ]
    ring

end LaurentLogSeries
end MolecularGround
