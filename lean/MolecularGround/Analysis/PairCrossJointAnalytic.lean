module
public import MolecularGround.Analysis.PairCrossSeries
open Filter Topology
open scoped InnerProductSpace ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Joint analyticity, both directions and the radius ratio, of the
reciprocal distance. This is needed for derivative jet forcing,
not just convergence of the scalar radius series. -/
theorem analyticAt_invNorm_joint (x z : R3) (t : ℝ) (h : x-t•z≠0) :
    AnalyticAt ℝ (fun a : (R3×R3)×ℝ => 1/‖a.1.1-a.2•a.1.2‖) ((x,z),t) := by
  let q (a : (R3×R3)×ℝ) : ℝ := ∑ i : Fin 3,(a.1.1 i-a.2*a.1.2 i)^2
  have hq (a : (R3×R3)×ℝ) : q a=‖a.1.1-a.2•a.1.2‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold q
    apply Finset.sum_congr rfl
    intro i hi
    simp [Real.norm_eq_abs,sq_abs]
  have hqpos : 0<q ((x,z),t) := by rw [hq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 h)
  have hA (i : Fin 3) : AnalyticAt ℝ (fun a : (R3×R3)×ℝ => a.1.1 i) ((x,z),t) := by
    let L : ((R3×R3)×ℝ)→L[ℝ]ℝ :=
      (EuclideanSpace.proj i).comp ((ContinuousLinearMap.fst ℝ R3 R3).comp (ContinuousLinearMap.fst ℝ (R3×R3) ℝ))
    exact L.analyticAt _
  have hB (i : Fin 3) : AnalyticAt ℝ (fun a : (R3×R3)×ℝ => a.1.2 i) ((x,z),t) := by
    let L : ((R3×R3)×ℝ)→L[ℝ]ℝ :=
      (EuclideanSpace.proj i).comp ((ContinuousLinearMap.snd ℝ R3 R3).comp (ContinuousLinearMap.fst ℝ (R3×R3) ℝ))
    exact L.analyticAt _
  have hT : AnalyticAt ℝ (fun a : (R3×R3)×ℝ => a.2) ((x,z),t) :=
    (ContinuousLinearMap.snd ℝ (R3×R3) ℝ).analyticAt _
  have ha : AnalyticAt ℝ q ((x,z),t) := by
    unfold q
    convert (Finset.analyticAt_sum Finset.univ fun i _=>((hA i).sub (hT.mul (hB i))).pow 2) using 1
    funext a
    simp
  have hlog0 : AnalyticAt ℝ (fun a : (R3×R3)×ℝ=>Real.log (q a)) ((x,z),t) :=
    ((analyticAt_id : AnalyticAt ℝ (fun x : ℝ=>x) (q ((x,z),t))).log hqpos).comp ha
  have hlog := hlog0.mul (analyticAt_const (v:=(-1/2:ℝ)))
  have hexp := hlog.rexp
  apply hexp.congr
  filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hqpos)] with a hqa
  have hn : 0<‖a.1.1-a.2•a.1.2‖ := by
    rw [hq] at hqa
    exact lt_of_le_of_ne (norm_nonneg _) (fun he=>by rw [←he,zero_pow (by decide)] at hqa; exact (lt_irrefl _ hqa))
  change Real.exp (Real.log (q a) * (-1/2))=1/‖a.1.1-a.2•a.1.2‖
  rw [hq,Real.log_pow]
  push_cast
  rw [show 2*Real.log ‖a.1.1-a.2•a.1.2‖*(-1/2:ℝ)= -Real.log ‖a.1.1-a.2•a.1.2‖ by ring,
    Real.exp_neg,Real.exp_log hn,one_div]

end MolecularGround
