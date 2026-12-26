module
public import MolecularGround.Analysis.LaurentLogSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
open Filter Topology Polynomial
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace LaurentLogSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Finite sums commute with a summable family. -/
lemma hasSum_finset {ι α : Type*} (s : Finset ι) (f : ι → α → E) (a : ι → E)
    (h : ∀ j ∈ s, HasSum (f j) (a j)) :
    HasSum (fun n => ∑ j∈s, f j n) (∑ j∈s,a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasSum_zero : HasSum (fun _ : α => (0:E)) 0)
  | @insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using
      (h j (Finset.mem_insert_self _ _)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma summable_geom_smul (a : ℕ→E) {C B x : ℝ}
    (hC : 0≤C) (hB : 0<B) (hx : 0≤x) (hBx : B*x<1)
    (ha : ∀ n, ‖a n‖≤C*B^n) :
    Summable (fun n => x^n • a n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_norm_lt_one
    (show ‖B*x‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hB.le hx)])).mul_left C)
  intro n
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx n),mul_pow]
  exact (mul_le_mul_of_nonneg_left (ha n) (pow_nonneg hx n)).trans_eq (by ring)

def term (F : LaurentLogSeries E) (n : ℕ) (x : ℝ) : E :=
  ∑ k∈Finset.range (F.logDegree+1), (x^(F.lower+(n:ℤ))*Real.log x^k) • F.coeff n k

/-- The coefficient-series evaluation equals the sum of Laurent-log terms
when geometrically convergent. -/
lemma hasSum_term (F : LaurentLogSeries E) {C B x : ℝ}
    (hC : 0≤C) (hB : 0<B) (hx : 0<x) (hBx : B*x<1)
    (ha : ∀ n k, ‖F.coeff n k‖≤C*B^n) :
    HasSum (fun n=>F.term n x) (F.eval x) := by
  have h (k : ℕ) : HasSum (fun n => x^n • F.coeff n k) (∑' n,x^n • F.coeff n k) :=
    (summable_geom_smul (fun n=>F.coeff n k) hC hB hx.le hBx (fun n=>ha n k)).hasSum
  have hs := hasSum_finset (Finset.range (F.logDegree+1))
    (fun k n => Real.log x^k • (x^n • F.coeff n k))
    (fun k=>Real.log x^k • (∑' n,x^n • F.coeff n k))
    (fun k _ => (h k).const_smul _)
  have hs' := hs.const_smul (x^F.lower)
  convert hs' using 1
  · funext n
    rw [term,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [smul_smul,smul_smul,zpow_add₀ hx.ne',zpow_natCast]
    congr 1
    ring
  · rfl

/-- Exact coefficient evaluation of a nonresonant primitive polynomial. -/
lemma eval_logAntiPoly (m : ℤ) (j K : ℕ) (hK : j≤K) (l : ℝ) :
    (logAntiPoly m j).eval l = ∑ k∈Finset.range (K+1), (logAntiPoly m j).coeff k*l^k := by
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_subset
  · intro k hk
    apply Finset.mem_range.2
    by_contra! hn
    exact (Polynomial.mem_support_iff.1 hk) (logAntiPoly_coeff_zero m j k (by omega))
  · intro k hk hn
    rw [show (logAntiPoly m j).coeff k=0 from not_ne_iff.1 (fun h=>hn (Polynomial.mem_support_iff.2 h))]; simp

lemma primitive_eval (m : ℤ) (j K : ℕ) (hK : j+1≤K) (x : ℝ) :
    logLaurentPrimitive m j x =
      ∑ k∈Finset.range (K+1), (x^(m+1)*Real.log x^k)*primitiveLogCoeff m j k := by
  unfold logLaurentPrimitive primitiveLogCoeff
  by_cases hm : m=(-1)
  · subst m
    simp only [if_true,neg_add_cancel,zpow_zero,one_mul,mul_ite,mul_zero]
    rw [Finset.sum_ite_eq' _ _ _]
    have hk : j+1∈Finset.range (K+1) := Finset.mem_range.2 (by omega)
    simp [hk,div_eq_mul_inv]
  · simp only [if_neg hm]
    rw [eval_logAntiPoly m j K (by omega),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring

end LaurentLogSeries
end MolecularGround
