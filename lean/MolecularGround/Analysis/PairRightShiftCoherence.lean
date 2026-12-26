module
public import MolecularGround.Analysis.PairRightShiftCharts
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shifted branch of any chosen endpoint chart agrees with
the neighboring chart at its center. Freeze angular factors there:
smoothness at the original center need not hold on one common
neighborhood for every derivative. -/
theorem IsPairRightShiftChart.coherent {f : E×ℝ→ℝ→ℂ} {T : ℝ}
    {V : Set E} {A : ℕ} (G : ∀ a : E,Fin (A+1)→JointLaurentSection E ℂ a)
    (hG : ∀ a∈V,IsPairRightShiftChart f T a (G a))
    {a : E} (ha : a∈V) :
    ∀ᶠ b in 𝓝 a,b∈V → ∃ R>0,∀ u,0<u → u<R → ∀ τ lam,
      twoLogShift (G b) b u τ lam=twoLogShift (G a) b u τ lam := by
  obtain ⟨R,hR,hRa⟩ := hG a ha
  have hA : ∀ᶠ b in 𝓝 a,∀ (j : Fin (A+1)) (k : Fin (G a j).size),
      AnalyticAt ℝ ((G a j).analytic k) (b,0) := by
    apply eventually_all.2
    intro j
    apply eventually_all.2
    intro k
    exact (continuous_id.prodMk continuous_const).continuousAt.eventually
      ((G a j).analytic_at k).eventually_analyticAt
  filter_upwards [hA,ball_mem_nhds a hR] with b hbA hb hbV
  have hba : ‖b-a‖<R := by simpa only [mem_ball,dist_eq_norm] using hb
  obtain ⟨S,hS,hSb⟩ := hG b hbV
  have hcoeff (j : Fin (A+1)) : ∀ᶠ u in 𝓝[>] (0:ℝ),
      (G b j).eval b u=(G a j).eval b u := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hR hS)] with u hu
    refine pair_finite_log_coeff_eq (f:=fun j=>(G b j).eval b u)
      (g:=fun j=>(G a j).eval b u) ?_ j
    intro τ
    have hh := (hSb b u (by simpa using hS) hu.1 (hu.2.trans_le (min_le_right _ _)) τ).symm.trans
      (hRa b u hba hu.1 (hu.2.trans_le (min_le_left _ _)) τ)
    simpa only [twoLogShift,add_zero,JointLaurentSection.evalWithLog,JointLaurentSection.eval] using hh
  let H (j : Fin (A+1)) : JointLaurentSection E ℂ b :=
    ⟨(G a j).size,fun k _=>(G a j).angular k b,fun _=>contDiffAt_const,
      (G a j).analytic,hbA j,(G a j).power,(G a j).logPower⟩
  have hEval (j : Fin (A+1)) (u l : ℝ) : (H j).evalWithLog b u l=(G a j).evalWithLog b u l := rfl
  have he (j : Fin (A+1)) : ∃ q>0,∀ u,0<u → u<q → ∀ l,
      (G b j).evalWithLog b u l=(G a j).evalWithLog b u l := by
    let P := G b j
    let Q := H j
    let p : ℤ := -(∑ k, |P.power k| + ∑ k, |Q.power k|)
    have hp (k : Fin P.size) : p ≤ P.power k := by
      have h1 := Finset.single_le_sum (f:=fun k=>|P.power k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ k)
      have h2 := Finset.sum_nonneg (s:=Finset.univ) (fun k (_ : k∈Finset.univ)=>abs_nonneg (Q.power k))
      have h3 := neg_abs_le (P.power k)
      dsimp [p]; omega
    have hq (k : Fin Q.size) : p ≤ Q.power k := by
      have h1 := Finset.single_le_sum (f:=fun k=>|Q.power k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ k)
      have h2 := Finset.sum_nonneg (s:=Finset.univ) (fun k (_ : k∈Finset.univ)=>abs_nonneg (P.power k))
      have h3 := neg_abs_le (Q.power k)
      dsimp [p]; omega
    obtain ⟨q,hq',hh⟩ := P.evalWithLog_eq_of_eventuallyEval Q p b P.analytic_at Q.analytic_at hp hq
      (hcoeff j)
    exact ⟨q,hq',fun u hu huq l=>(hh u hu huq l).trans (hEval j u l)⟩
  choose r hr hre using he
  obtain ⟨q,hq,hqr⟩ := JointLaurentSection.finite_common_radius r hr
  refine ⟨q,hq,fun u hu huq τ lam=>?_⟩
  unfold twoLogShift
  exact Finset.sum_congr rfl fun j _=>by rw [hre j u hu (huq.trans_le (hqr j))]

end MolecularGround
