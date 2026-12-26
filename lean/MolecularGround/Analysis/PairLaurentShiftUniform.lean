module
public import MolecularGround.Analysis.PairLaurentShiftWellDefined
open Filter Topology Metric
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace JointLaurentSection
variable {a₀ : E}

/-- Evaluation at an independent fixed logarithm is analytic
in the positive endpoint variable wherever the factors are analytic. -/
lemma evalWithLog_analyticAt (G : JointLaurentSection E ℂ a₀) (a : E)
    {t : ℝ} (ht : 0<t) (l : ℝ)
    (ha : ∀ j,AnalyticAt ℝ (G.analytic j) (a,t)) :
    AnalyticAt ℝ (fun s=>G.evalWithLog a s l) t := by
  unfold evalWithLog
  convert (Finset.analyticAt_sum (f:=fun (j : Fin G.size) s=>(G.angular j a*(s^G.power j*l^G.logPower j)) • G.analytic j (a,s)) Finset.univ ?_) using 1
  · funext s; simp only [Finset.sum_apply]
  
  intro j _
  have h := (ha j).comp (analyticAt_const.prod analyticAt_id)
  have hz : AnalyticAt ℝ (fun s : ℝ=>s^G.power j) t :=
    (analyticAt_id : AnalyticAt ℝ (fun s : ℝ=>s) t).zpow ht.ne'
  have hsc : AnalyticAt ℝ (fun s : ℝ=>G.angular j a*(s^G.power j*l^G.logPower j)) t :=
    analyticAt_const.mul (hz.mul analyticAt_const)
  exact hsc.smul h

/-- Well-definedness of log translation on a common endpoint
tube. A separate small radial radius for each angular point is enough
because analytic uniqueness extends its fixed-log identity to the
entire common positive interval. -/
theorem evalWithLog_eq_on_tube (G H : JointLaurentSection E ℂ a₀)
    (pmin : ℤ) (hG : ∀ j,pmin≤G.power j) (hH : ∀ j,pmin≤H.power j)
    {δ : ℝ} (hδ : 0<δ)
    (he : ∀ a t,‖a-a₀‖<δ → 0<t → t<δ → G.eval a t=H.eval a t) :
    ∃ q>0,∀ a t,‖a-a₀‖<q → 0<t → t<q → ∀ l,
      G.evalWithLog a t l=H.evalWithLog a t l := by
  choose r hr hg using fun j : Fin G.size=>(G.analytic_at j).exists_ball_analyticOnNhd
  choose s hs hh using fun j : Fin H.size=>(H.analytic_at j).exists_ball_analyticOnNhd
  obtain ⟨R,hR,hRr⟩ := finite_common_radius r hr
  obtain ⟨S,hS,hSs⟩ := finite_common_radius s hs
  let q := min δ (min R S)
  have hq : 0<q := lt_min hδ (lt_min hR hS)
  refine ⟨q,hq,fun a t ha ht htq l=>?_⟩
  have hmem {Q : ℝ} (hQ : q≤Q) {v : ℝ} (hv : |v|<q) :
      (a,v)∈ball (a₀,(0:ℝ)) Q := by
    rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs]
    exact (max_lt ha hv).trans_le hQ
  have hg' (v : ℝ) (hv : |v|<q) (j : Fin G.size) : AnalyticAt ℝ (G.analytic j) (a,v) :=
    hg j _ (hmem ((min_le_right _ _).trans ((min_le_left _ _).trans (hRr j))) hv)
  have hh' (v : ℝ) (hv : |v|<q) (j : Fin H.size) : AnalyticAt ℝ (H.analytic j) (a,v) :=
    hh j _ (hmem ((min_le_right _ _).trans ((min_le_right _ _).trans (hSs j))) hv)
  have hEq : G.eval a =ᶠ[𝓝[>] (0:ℝ)] H.eval a := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with v hv
    exact he a v (ha.trans_le (min_le_left _ _)) hv.1 hv.2
  obtain ⟨p,hp,heq⟩ := G.evalWithLog_eq_of_eventuallyEval H pmin a
    (hg' 0 (by simpa using hq)) (hh' 0 (by simpa using hq)) hG hH hEq
  let I := Set.Ioo (0:ℝ) q
  have hgI : AnalyticOnNhd ℝ (fun v=>G.evalWithLog a v l) I :=
    fun v hv=>G.evalWithLog_analyticAt a hv.1 l (hg' v (by simpa [abs_of_pos hv.1] using hv.2))
  have hhI : AnalyticOnNhd ℝ (fun v=>H.evalWithLog a v l) I :=
    fun v hv=>H.evalWithLog_analyticAt a hv.1 l (hh' v (by simpa [abs_of_pos hv.1] using hv.2))
  let b := min p q/2
  have hb : 0<b := by dsimp [b]; positivity
  have hbp : b<p := by dsimp [b]; linarith [min_le_left p q]
  have hbq : b<q := by dsimp [b]; linarith [min_le_right p q]
  have hloc : (fun v=>G.evalWithLog a v l) =ᶠ[𝓝 b] (fun v=>H.evalWithLog a v l) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show b∈Set.Ioo 0 p from ⟨hb,hbp⟩)] with v hv
    exact heq v hv.1 hv.2 l
  exact hgI.eqOn_of_preconnected_of_eventuallyEq hhI isPreconnected_Ioo
    (show b∈I from ⟨hb,hbq⟩) hloc (show t∈I from ⟨ht,htq⟩)
end JointLaurentSection
end MolecularGround
