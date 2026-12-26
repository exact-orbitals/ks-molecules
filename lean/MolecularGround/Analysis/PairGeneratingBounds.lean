module
public import MolecularGround.Analysis.PairCharacteristicEvaluation
public import MolecularGround.Analysis.PairGeneratingRelation
public import MolecularGround.Analysis.PairLogDegree
open MvPolynomial Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Evaluated logarithmic polynomials retain the original geometric base
uniformly in the choice of independent log values. Only the prefactor
depends on them. -/
lemma pairLogEval_geometric_bound (c : ℕ→PairLogPolynomial) {K : ℕ}
    (hK : ∀ n,(c n).totalDegree≤K) {A B : ℝ} (hA : 0≤A)
    (hg : ∀ n,pairLogNorm (c n)≤A*B^n) (a b : ℝ) :
    ∃ C≥0,∀ n,‖pairLogEval a b (c n)‖≤C*B^n := by
  let M := max 1 (max |a| |b|)
  let L := ((K+1:ℕ):ℝ)^2*M^(2*K)
  have hL : 0≤L := by dsimp [L,M]; positivity
  refine ⟨L*A,by positivity,fun n=>?_⟩
  exact ((pairLogEval_norm_le_grid _ (hK n) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).trans
    (mul_le_mul_of_nonneg_left (hg n) hL)).trans_eq (by ring)

lemma pairCrossConvolution_geometric (u c : ℕ→ℂ) {U C B : ℝ}
    (hU : 0≤U) (hC : 0≤C) (hB : 0<B)
    (hu : ∀ n,‖u n‖≤U*B^n) (hc : ∀ n,‖c n‖≤C*B^n) :
    ∀ n,‖pairCrossConvolution u c n‖≤(U*C)*(2*B)^n := by
  intro n
  unfold pairCrossConvolution
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k∈Finset.range (n+1),U*C*B^n := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k≤n := by have := Finset.mem_range.1 hk; omega
      rw [norm_mul]
      refine (mul_le_mul (hu (n-k)) (hc k) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show U*B^(n-k)*(C*B^k)=U*C*(B^(n-k)*B^k) by ring,
        ←pow_add,Nat.sub_add_cancel hkn]
    _ = (U*C)*B^n*((n+1:ℕ):ℝ) := by simp; ring
    _ ≤ _ := by
      have hn : n+1≤(2:ℕ)^n := by
        induction n with
        | zero=>simp
        | succ n ih=>rw [pow_succ]; omega
      have hn' : ((n+1:ℕ):ℝ)≤(2:ℝ)^n := by exact_mod_cast hn
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hn' (by positivity : 0≤(U*C)*B^n)).trans_eq (by ring)

lemma pairPowerMoment_summable (c : ℕ→ℂ) {C B t : ℝ}
    (hC : 0≤C) (hB : 0<B) (ht : 0≤t) (hBt : 2*B*t<1)
    (hc : ∀ n,‖c n‖≤C*B^n) :
    Summable (pairPowerTerm (fun n : ℕ=>(n:ℂ)*c n) t) := by
  apply pairPowerTerm_summable _ hC (by positivity : 0<2*B) ht hBt
  intro n
  have hn : n≤(2:ℕ)^n := by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ]
      have hp : 0<(2:ℕ)^n := by positivity
      omega
  have hn' : (n:ℝ)≤(2:ℝ)^n := by exact_mod_cast hn
  rw [norm_mul,Complex.norm_natCast]
  exact (mul_le_mul hn' (hc n) (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)
end MolecularGround
