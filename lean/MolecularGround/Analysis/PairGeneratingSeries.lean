module
public import MolecularGround.Analysis.GeometricPowerSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Complex.Basic

open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Scalar generating series of the evaluated log coefficients. -/
def pairPowerSum (c : ℕ→ℂ) (t : ℝ) : ℂ := ∑' n,(t:ℂ)^n*c n

def pairPowerTerm (c : ℕ→ℂ) (t : ℝ) (n : ℕ) : ℂ := (t:ℂ)^n*c n

lemma pairPowerTerm_summable_norm (c : ℕ→ℂ) {A B t : ℝ}
    (hA : 0≤A) (hB : 0<B) (ht : 0≤t) (hBt : B*t<1)
    (h : ∀ n,‖c n‖≤A*B^n) :
    Summable (fun n=>‖pairPowerTerm c t n‖) := by
  have hgeo : Summable (fun n : ℕ=>(B*t)^n) :=
    summable_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact hBt)
  refine Summable.of_nonneg_of_le (g:=fun n=>‖pairPowerTerm c t n‖) (fun _=>norm_nonneg _)
    (f:=fun n=>A*(B*t)^n) ?_ (hgeo.mul_left A)
  intro n
  rw [pairPowerTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,mul_pow]
  exact (mul_le_mul_of_nonneg_left (h n) (pow_nonneg ht n)).trans_eq (by ring)

lemma pairPowerTerm_summable (c : ℕ→ℂ) {A B t : ℝ}
    (hA : 0≤A) (hB : 0<B) (ht : 0≤t) (hBt : B*t<1)
    (h : ∀ n,‖c n‖≤A*B^n) :
    Summable (pairPowerTerm c t) :=
  (pairPowerTerm_summable_norm c hA hB ht hBt h).of_norm

/-- A finite-prefix zero and a shifted coefficient sequence multiply
the generating series by precisely t^s. -/
lemma pairPowerSum_shift (c : ℕ→ℂ) (t : ℝ) (s : ℕ)
    (h : Summable (pairPowerTerm c t)) :
    HasSum (pairPowerTerm (fun n=>if s≤n then c (n-s) else 0) t)
      ((t:ℂ)^s*pairPowerSum c t) := by
  let f := pairPowerTerm (fun n=>if s≤n then c (n-s) else 0) t
  have htail : HasSum (fun n=>f (n+s)) ((t:ℂ)^s*pairPowerSum c t) := by
    convert h.hasSum.mul_left ((t:ℂ)^s) using 1
    · funext n
      simp [f,pairPowerTerm,pow_add]
      ring
    · rfl
  have hz : ∑ n∈Finset.range s,f n=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [f,pairPowerTerm,not_le_of_gt (Finset.mem_range.1 hn)]
  simpa only [hz,add_zero] using (hasSum_nat_add_iff s).1 htail

/-- Exact Cauchy product, including absolute convergence for the
coefficient sums, at the chosen evaluation radius. -/
lemma pairPowerSum_convolution (u c : ℕ→ℂ) (t : ℝ)
    (hu : Summable fun n=>‖pairPowerTerm u t n‖)
    (hc : Summable fun n=>‖pairPowerTerm c t n‖) :
    pairPowerSum u t*pairPowerSum c t =
      pairPowerSum (fun n=>∑ k∈Finset.range (n+1),u (n-k)*c k) t := by
  unfold pairPowerSum
  rw [mul_comm]
  change (∑' n,pairPowerTerm c t n)*(∑' n,pairPowerTerm u t n)=_
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hc hu]
  congr 1
  funext n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k≤n := by have := Finset.mem_range.1 hk; omega
  simp only [pairPowerTerm]
  have he : (t:ℂ)^k*(t:ℂ)^(n-k)=(t:ℂ)^n := by
    rw [←pow_add,Nat.add_sub_of_le hkn]
  calc
    _ = ((t:ℂ)^k*(t:ℂ)^(n-k))*(u (n-k)*c k) := by ring
    _ = _ := by rw [he]

end MolecularGround
