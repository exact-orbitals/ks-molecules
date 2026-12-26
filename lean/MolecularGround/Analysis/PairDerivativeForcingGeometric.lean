module
public import MolecularGround.Analysis.PairLeadingAngleDerivative
public import MolecularGround.Analysis.PairLogConvergence
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- The derivative-convolution contribution, with the shifted index used
in the physical recurrence, is geometric whenever both input families
are geometric. -/
lemma pairLogNorm_shiftedConvolution_geometric (u : ℕ→ℂ) (c : ℕ→PairLogPolynomial)
    {A B U R : ℝ} (hA : 0≤A) (hB : 0<B) (hU : 0≤U) (hR : 0<R)
    (hc : ∀ n,pairLogNorm (c n)≤A*B^n) (hu : ∀ n,‖u n‖≤U*R^n) :
    ∀ n,pairLogNorm (-(∑ k∈Finset.range (n-1),u (n-k-1) • c k))≤
      (A*U)*(2*max 1 (max B R))^n := by
  intro n
  let M := max 1 (max B R)
  have hM : 1≤M := le_max_left _ _
  have hterm (k : ℕ) (hk : k∈Finset.range (n-1)) :
      pairLogNorm (u (n-k-1) • c k)≤A*U*M^n := by
    have hk' := Finset.mem_range.1 hk
    have h1 := (hu (n-k-1)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR.le ((le_max_right B R).trans (le_max_right 1 _)) _) hU)
    have h2 := (hc k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB.le ((le_max_left B R).trans (le_max_right 1 _)) _) hA)
    refine (pairLogNorm_smul_le _ _).trans ((mul_le_mul h1 h2 (pairLogNorm_nonneg _) (by positivity)).trans ?_)
    rw [←mul_mul_mul_comm,←pow_add,show n-k-1+k=n-1 by omega,mul_comm U A]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by omega)) (by positivity)
  have hn : (n-1:ℕ)≤(2:ℕ)^n := by
    have h : ∀ k : ℕ,k+1≤(2:ℕ)^k := by
      intro k
      induction k with
      | zero=>simp
      | succ k ih=>rw [pow_succ]; omega
    have hh := h n
    omega
  have hn' : ((n-1:ℕ):ℝ)≤(2:ℝ)^n := by exact_mod_cast hn
  have hneg := pairLogNorm_smul_le (-1:ℂ) (∑ k∈Finset.range (n-1),u (n-k-1) • c k)
  simp only [neg_one_smul,norm_neg,norm_one,one_mul] at hneg
  calc
    _ ≤ pairLogNorm (∑ k∈Finset.range (n-1),u (n-k-1) • c k) := hneg
    _ ≤ ∑ k∈Finset.range (n-1),pairLogNorm (u (n-k-1) • c k) := pairLogNorm_sum_le _ _
    _ ≤ ∑ k∈Finset.range (n-1),A*U*M^n := Finset.sum_le_sum hterm
    _ = ((n-1:ℕ):ℝ)*(A*U*M^n) := by simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^n*(A*U*M^n) := mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = _ := by rw [mul_pow]; ring

end MolecularGround
