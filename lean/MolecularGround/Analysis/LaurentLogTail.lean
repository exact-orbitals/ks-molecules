module
public import MolecularGround.Analysis.LaurentLogDifferentiation
public import MolecularGround.Analysis.PositiveLogLimits
open Filter Topology
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace LaurentLogSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Quantitative first-order bound on the tail of each analytic coefficient. -/
lemma norm_geometric_tail (a : ℕ→E) {C B x : ℝ} (hC : 0≤C) (hB : 0<B)
    (hx : 0≤x) (hBx : B*x≤1/2) (h : ∀ n, ‖a n‖≤C*B^n) :
    ‖∑' n,x^(n+1) • a (n+1)‖ ≤ (2*C*B)*x := by
  have hgeom : ‖B*x‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hB.le hx)]; linarith
  have hs : Summable (fun n : ℕ => (C*(B*x))*(B*x)^n) :=
    (summable_geometric_of_norm_lt_one hgeom).mul_left _
  have hterm (n : ℕ) : ‖x^(n+1) • a (n+1)‖ ≤ (C*(B*x))*(B*x)^n := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx _)]
    refine (mul_le_mul_of_nonneg_left (h (n+1)) (pow_nonneg hx _)).trans_eq ?_
    rw [pow_succ,pow_succ,mul_pow]
    ring
  have hn : Summable (fun n : ℕ => ‖x^(n+1) • a (n+1)‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hterm hs
  calc
    _ ≤ ∑' n, ‖x^(n+1) • a (n+1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, (C*(B*x))*(B*x)^n := Summable.tsum_le_tsum hterm hn hs
    _ = C*(B*x)*(1-B*x)⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hgeom]
    _ ≤ _ := by
      have hi : (1-B*x)⁻¹≤2 := by
        rw [inv_le_iff_one_le_mul₀ (show 0<1-B*x by linarith)]
        linarith
      calc
        _ ≤ C*(B*x)*2 := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = _ := by ring

lemma coeff_tsum_eq_const_add_tail (a : ℕ→E) {C B x : ℝ}
    (hC : 0≤C) (hB : 0<B) (hx : 0≤x) (hBx : B*x<1)
    (h : ∀ n, ‖a n‖≤C*B^n) :
    (∑' n,x^n • a n)=a 0+(∑' n,x^(n+1) • a (n+1)) := by
  simpa using (summable_geom_smul a hC hB hx hBx h).tsum_eq_zero_add

/-- Factor off the initial n zero coefficients exactly, before doing any
logarithmic normalization. -/
lemma coeff_tsum_shift (a : ℕ→E) {C B x : ℝ}
    (hC : 0≤C) (hB : 0<B) (hx : 0≤x) (hBx : B*x<1)
    (h : ∀ n, ‖a n‖≤C*B^n) (k : ℕ) (hz : ∀ n<k, a n=0) :
    (∑' n,x^n • a n)=x^k • ∑' n,x^n • a (n+k) := by
  have hs := summable_geom_smul a hC hB hx hBx h
  have hshift : Summable (fun n=>x^n • a (n+k)) :=
    summable_geom_smul _ (show 0≤C*B^k by positivity) hB hx hBx
      (fun n => (h (n+k)).trans_eq (by rw [pow_add]; ring))
  rw [←hs.sum_add_tsum_nat_add k]
  have hzero : (∑ i∈Finset.range k,x^i • a i)=0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hz i (Finset.mem_range.1 hi),smul_zero])
  rw [hzero,zero_add,←hshift.tsum_const_smul (x^k)]
  apply tsum_congr
  intro n
  rw [pow_add,smul_smul,mul_comm]

end LaurentLogSeries
end MolecularGround
