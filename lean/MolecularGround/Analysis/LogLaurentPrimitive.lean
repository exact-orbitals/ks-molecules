module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
open Polynomial
@[expose] public noncomputable section
namespace MolecularGround

/-- Polynomial in log x occurring in a nonresonant primitive of
x^m (log x)^k, with common factor x^(m+1). -/
def logAntiPoly (m : ℤ) : ℕ → Polynomial ℝ
  | 0 => C (((m+1:ℤ):ℝ)⁻¹)
  | k+1 => C (((m+1:ℤ):ℝ)⁻¹) * (X^(k+1) - C (k+1:ℝ)*logAntiPoly m k)

/-- The explicit primitive. At resonance m=-1 a single extra logarithm
replaces the Laurent power, and no negative-power term is introduced. -/
def logLaurentPrimitive (m : ℤ) (k : ℕ) (x : ℝ) : ℝ :=
  if m=(-1) then (Real.log x)^(k+1)/(k+1:ℝ) else x^(m+1)*(logAntiPoly m k).eval (Real.log x)

lemma logLaurentPrimitive_zero (m : ℤ) (hm : m≠-1) (x : ℝ) :
    logLaurentPrimitive m 0 x=x^(m+1)/((m+1:ℤ):ℝ) := by
  simp [logLaurentPrimitive,hm,logAntiPoly,div_eq_mul_inv]

lemma logLaurentPrimitive_succ (m : ℤ) (hm : m≠-1) (k : ℕ) (x : ℝ) :
    logLaurentPrimitive m (k+1) x =
      (x^(m+1)*(Real.log x)^(k+1)-(k+1:ℝ)*logLaurentPrimitive m k x)/((m+1:ℤ):ℝ) := by
  simp [logLaurentPrimitive,hm,logAntiPoly,div_eq_mul_inv]
  ring

/-- The primitive has exactly the desired derivative on the positive real
branch. -/
theorem logLaurentPrimitive_hasDerivAt (m : ℤ) (k : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (logLaurentPrimitive m k) (x^m*(Real.log x)^k) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  by_cases hm : m=(-1)
  · subst m
    have h := (hlog.pow (k+1)).div_const (k+1:ℝ)
    convert h using 1
    · funext y
      simp [logLaurentPrimitive]
    · simp only [zpow_neg_one,Nat.add_sub_cancel,Nat.cast_succ]
      field_simp
  · have hmn : ((m+1:ℤ):ℝ)≠0 := by
      exact_mod_cast (show m+1≠0 by omega)
    have hp : HasDerivAt (fun y:ℝ => y^(m+1)) (((m+1:ℤ):ℝ)*x^m) x := by
      first
      | simpa using (hasDerivAt_zpow (m+1) (Or.inl hx.ne'))
      | simpa using (hasDerivAt_zpow (m+1) hx.ne')
      | simpa using (hasDerivAt_zpow (m+1) x (Or.inl hx.ne'))
    induction k with
    | zero =>
      convert hp.div_const (((m+1:ℤ):ℝ)) using 1
      · funext y
        exact logLaurentPrimitive_zero m hm y
      · rw [pow_zero,mul_one]
        field_simp <;> ring
    | succ k ih =>
      convert ((hp.mul (hlog.pow (k+1))).sub (ih.const_mul (k+1:ℝ))).div_const (((m+1:ℤ):ℝ)) using 1
      · funext y
        exact logLaurentPrimitive_succ m hm k y
      · rw [zpow_add₀ hx.ne',zpow_one,Nat.add_sub_cancel,Nat.cast_succ]
        simp only [Pi.pow_apply]
        field_simp [hmn,hx.ne'] <;> ring

/-- Uniform bound on every nonresonant primitive polynomial coefficient,
independent of the integer Laurent exponent m. This is the reason
geometric convergence survives termwise integration. -/
def logAntiBound : ℕ → ℝ
  | 0 => 1
  | k+1 => 1+(k+1:ℝ)*logAntiBound k

lemma logAntiBound_nonneg (k : ℕ) : 0≤logAntiBound k := by
  induction k with
  | zero => simp [logAntiBound]
  | succ k ih =>
    simp only [logAntiBound]
    positivity

lemma abs_logAntiPoly_coeff_le (m : ℤ) (hm : m≠-1) (k j : ℕ) :
    |(logAntiPoly m k).coeff j|≤logAntiBound k := by
  have hmn : m+1≠0 := by omega
  have hi : 1≤|((m+1:ℤ):ℝ)| := by
    rw [←Int.cast_abs]
    exact_mod_cast Int.one_le_abs hmn
  have hInv : |(((m+1:ℤ):ℝ)⁻¹)|≤1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hi
  induction k with
  | zero =>
    simp only [logAntiPoly,logAntiBound,coeff_C]
    split_ifs
    · exact hInv
    · simp
  | succ k ih =>
    simp only [logAntiPoly,logAntiBound,coeff_C_mul,coeff_sub,coeff_X_pow,abs_mul]
    have h1 : |(if j=k+1 then (1:ℝ) else 0)|≤1 := by split_ifs <;> norm_num
    have h2 : |(C (k+1:ℝ)*logAntiPoly m k).coeff j| ≤
        (k+1:ℝ)*logAntiBound k := by
      rw [coeff_C_mul,abs_mul,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    rw [coeff_C_mul] at h2
    exact (mul_le_of_le_one_left (abs_nonneg _) hInv).trans
      ((abs_sub _ _).trans (add_le_add h1 h2))

/-- Nonresonant primitive polynomials do not increase log degree. -/
lemma logAntiPoly_coeff_zero (m : ℤ) (k j : ℕ) (hj : k<j) :
    (logAntiPoly m k).coeff j=0 := by
  induction k with
  | zero => simp only [logAntiPoly,coeff_C]; simp [Nat.ne_of_gt hj]
  | succ k ih =>
    have hkj : k<j := (Nat.lt_succ_self _).trans hj
    simp only [logAntiPoly,coeff_C_mul,coeff_sub,coeff_X_pow,ih hkj]; simp [Nat.ne_of_gt hj]

end MolecularGround
