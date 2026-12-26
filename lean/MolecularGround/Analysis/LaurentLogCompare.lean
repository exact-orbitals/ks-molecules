module
public import MolecularGround.Analysis.LaurentLogDerivative
public import MolecularGround.Analysis.LaurentLogDifferentiation
open Filter Topology
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace LaurentLogSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Difference of two series at the same lower Laurent order, with a
common finite logarithmic degree. -/
def difference (F G : LaurentLogSeries E) : LaurentLogSeries E where
  lower := F.lower
  logDegree := max F.logDegree G.logDegree
  coeff := fun n k=>F.coeff n k-G.coeff n k
  log_zero := by
    intro n k hk
    rw [F.log_zero n k (lt_of_le_of_lt (le_max_left _ _) hk),
      G.log_zero n k (lt_of_le_of_lt (le_max_right _ _) hk),sub_self]
  geometric := by
    obtain ⟨A,hA,B,hB,hf⟩ := F.geometric
    obtain ⟨C,hC,D,hD,hg⟩ := G.geometric
    refine ⟨A+C,by positivity,max B D,by positivity,fun n k=>?_⟩
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add ((hf n k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB.le (le_max_left B D) n) hA))
      ((hg n k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hD.le (le_max_right B D) n) hC))

lemma term_pad (F : LaurentLogSeries E) (K : ℕ) (hK : F.logDegree≤K)
    (n : ℕ) (x : ℝ) :
    F.term n x = ∑ k∈Finset.range (K+1),
      (x^(F.lower+(n:ℤ))*Real.log x^k) • F.coeff n k := by
  unfold term
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hK))
  intro k hk hk'
  rw [F.log_zero n k (by simp only [Finset.mem_range,not_lt] at hk'; omega),smul_zero]

lemma eventually_eval_difference (F G : LaurentLogSeries E) (hL : F.lower=G.lower) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,(F.difference G).eval x=F.eval x-G.eval x := by
  obtain ⟨A,hA,B,hB,hf⟩ := F.geometric
  obtain ⟨C,hC,D,hD,hg⟩ := G.geometric
  obtain ⟨M,hM,N,hN,hh⟩ := (F.difference G).geometric
  let R := 1/(2*max B (max D N))
  have hR : 0<R := by dsimp [R]; positivity
  filter_upwards [eventually_pos_lt R hR] with x hx
  have hmax : max B (max D N)*x<1 := by
    have h := mul_lt_mul_of_pos_left hx.2 (show 0<max B (max D N) by positivity)
    have he : max B (max D N)*R=1/2 := by dsimp [R]; field_simp
    linarith
  have hb : B*x<1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.1.le).trans_lt hmax
  have hd : D*x<1 := (mul_le_mul_of_nonneg_right ((le_max_left D N).trans (le_max_right B _)) hx.1.le).trans_lt hmax
  have hn : N*x<1 := (mul_le_mul_of_nonneg_right ((le_max_right D N).trans (le_max_right B _)) hx.1.le).trans_lt hmax
  have hs := (F.hasSum_term hA hB hx.1 hb hf).sub (G.hasSum_term hC hD hx.1 hd hg)
  have ht := (F.difference G).hasSum_term hM hN hx.1 hn hh
  have he (n : ℕ) : (F.difference G).term n x=F.term n x-G.term n x := by
    rw [F.term_pad _ (le_max_left _ G.logDegree),G.term_pad _ (le_max_right F.logDegree _)]
    simp only [term,difference,smul_sub,Finset.sum_sub_distrib,hL]
  simp_rw [he] at ht
  exact ht.unique hs

/-- Equality on the positive branch determines every coefficient, even
with different declared logarithmic degree bounds. -/
theorem coeff_eq_of_eventually_eval_eq (F G : LaurentLogSeries E) (hL : F.lower=G.lower)
    (h : F.eval =ᶠ[𝓝[>] (0:ℝ)] G.eval) :
    ∀ n k,F.coeff n k=G.coeff n k := by
  have hz : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ),(F.difference G).eval x=0 := by
    filter_upwards [h,F.eventually_eval_difference G hL] with x hx hD
    rw [hD,hx,sub_self]
  intro n k
  exact sub_eq_zero.1 ((F.difference G).all_coeff_zero_of_eval_zero hz n k)

end LaurentLogSeries
end MolecularGround
