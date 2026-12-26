module
public import MolecularGround.Analysis.PairQuotientUnit
public import MolecularGround.Analysis.PairCharacteristicGerm
open Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

/-- Analytic multiplier of the kth power of log t in the characteristic
substitution of a monomial with independent inner and outer logs. -/
def pairQuotientLogMultiplier {m : ℕ} (D d : ℝ) (j i : ℕ) (τ : ℝ)
    (v : ℕ×ℕ×ℕ) (p : (Config m×Config 1)×ℝ) : ℂ :=
  (pairQuotientUnit D d j i p : ℂ) *
    ((v.1.choose v.2.2 : ℕ):ℂ) *
    ((τ-Real.log (1-D*p.2/d):ℝ):ℂ)^(v.1-v.2.2+v.2.1)

lemma pairQuotientLogMultiplier_analyticAt {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ) (τ : ℝ)
    (v : ℕ×ℕ×ℕ) {a : Config m×Config 1} (ha : a∈pairNonparallel m) :
    AnalyticAt ℝ (pairQuotientLogMultiplier D d j i τ v) (a,0) := by
  have hu : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>1-D*p.2/d) (a,0) :=
    analyticAt_const.sub ((analyticAt_const.mul ((ContinuousLinearMap.snd ℝ (Config m×Config 1) ℝ).analyticAt _)).div analyticAt_const hd.ne')
  have hul : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>Real.log (1-D*p.2/d)) (a,0) := by
    have hp : 0 < (fun p : (Config m×Config 1)×ℝ=>1-D*p.2/d) (a,0) := by simp
    exact AnalyticAt.comp (f:=fun p : (Config m×Config 1)×ℝ=>1-D*p.2/d)
      (g:=Real.log) (analyticAt_log hp) hu
  have hq := pairQuotientUnit_analyticAt hD hd j i ha
  have hw : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>
      ((τ-Real.log (1-D*p.2/d):ℝ):ℂ)) (a,0) :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.sub hul)
  exact (((Complex.ofRealCLM.analyticAt _).comp hq).mul analyticAt_const).mul (hw.pow _)

lemma pairQuotient_binomial (K a : ℕ) (ha : a≤K) (l w : ℂ) :
    (l+w)^a=∑ k∈Finset.range (K+1), (a.choose k:ℂ)*l^k*w^(a-k) := by
  rw [add_pow]
  have hsub : Finset.range (a+1)⊆Finset.range (K+1) :=
    Finset.range_mono (Nat.succ_le_succ ha)
  calc
    _ = ∑ k∈Finset.range (a+1),(a.choose k:ℂ)*l^k*w^(a-k) :=
      Finset.sum_congr rfl (fun _ _=>by ring)
    _ = _ := Finset.sum_subset hsub (fun k hk hn=>by
      have hlt : a<k := by
        by_contra! hh
        exact hn (Finset.mem_range.2 (by omega))
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp)

end MolecularGround
