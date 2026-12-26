module
public import MolecularGround.Analysis.PairLaurentExtract
public import MolecularGround.Analysis.LaurentLogCompare
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace JointLaurentSection
variable {a₀ : E}

/-- Equality on the real positive endpoint branch determines the
extracted coefficient function at any angle where both
analytic factors are defined. -/
theorem extractCoeff_eq_of_eventuallyEval (G H : JointLaurentSection E ℂ a₀)
    (pmin : ℤ) (a : E)
    (hg : ∀ j,AnalyticAt ℝ (G.analytic j) (a,0))
    (hh : ∀ j,AnalyticAt ℝ (H.analytic j) (a,0))
    (hG : ∀ j,pmin≤G.power j) (hH : ∀ j,pmin≤H.power j)
    (he : G.eval a =ᶠ[𝓝[>] (0:ℝ)] H.eval a) :
    ∀ n k,G.extractCoeff pmin n k a=H.extractCoeff pmin n k a := by
  obtain ⟨R,hR,hgr⟩ := G.extractSeries_eval pmin a hg hG
  obtain ⟨S,hS,hhr⟩ := H.extractSeries_eval pmin a hh hH
  apply (G.extractSeries pmin a hg).coeff_eq_of_eventually_eval_eq
    (H.extractSeries pmin a hh) rfl
  filter_upwards [he,Ioo_mem_nhdsGT (lt_min hR hS)] with t ht hts
  rw [hgr t hts.1 (hts.2.trans_le (min_le_left _ _)),
    hhr t hts.1 (hts.2.trans_le (min_le_right _ _)),ht]

/-- The monodromy log translation of a Laurent-log germ is independent
of the chosen finite smooth-analytic representation. In fact its
evaluation agrees for all independent log values, not just log t. -/
theorem evalWithLog_eq_of_eventuallyEval (G H : JointLaurentSection E ℂ a₀)
    (pmin : ℤ) (a : E)
    (hg : ∀ j,AnalyticAt ℝ (G.analytic j) (a,0))
    (hh : ∀ j,AnalyticAt ℝ (H.analytic j) (a,0))
    (hG : ∀ j,pmin≤G.power j) (hH : ∀ j,pmin≤H.power j)
    (he : G.eval a =ᶠ[𝓝[>] (0:ℝ)] H.eval a) :
    ∃ R>0,∀ t,0<t → t<R → ∀ l,G.evalWithLog a t l=H.evalWithLog a t l := by
  obtain ⟨R,hR,hgr⟩ := G.extractSeries_evalWithLog pmin a hg hG
  obtain ⟨S,hS,hhr⟩ := H.extractSeries_evalWithLog pmin a hh hH
  let F := G.extractSeries pmin a hg
  let J := H.extractSeries pmin a hh
  have hc : ∀ n k,F.coeff n k=J.coeff n k := G.extractCoeff_eq_of_eventuallyEval H pmin a hg hh hG hH he
  refine ⟨min R S,lt_min hR hS,fun t ht htRS l=>?_⟩
  rw [←hgr t ht (htRS.trans_le (min_le_left _ _)) l,←hhr t ht (htRS.trans_le (min_le_right _ _)) l]
  change F.evalWithLog t l=J.evalWithLog t l
  let K := max F.logDegree J.logDegree
  have hpad (P : LaurentLogSeries ℂ) (hP : P.logDegree≤K) :
      P.evalWithLog t l=t^P.lower • ∑ k∈Finset.range (K+1),l^k • ∑' n,t^n • P.coeff n k := by
    unfold LaurentLogSeries.evalWithLog
    congr 1
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hP))
    intro k hk hn
    have hkn : P.logDegree<k := by
      simp only [Finset.mem_range,not_lt] at hn
      omega
    simp [P.log_zero _ _ hkn]
  rw [hpad F (le_max_left _ _),hpad J (le_max_right _ _)]
  simp_rw [hc]
  rfl

end JointLaurentSection
end MolecularGround
