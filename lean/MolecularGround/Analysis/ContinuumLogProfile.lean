module

public import MolecularGround.Analysis.QuantitativeInteriorCutoff

open Filter
open scoped ContDiff Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- A smooth logarithmic turn which is exactly flat until the positive
starting radius and after a multiplicative radial expansion. -/
def continuumLogTransition (R W : ℝ) (r : ℝ) : ℝ :=
  if r≤R then 0 else Real.smoothTransition (Real.log (r/R)/W)

theorem continuumLogTransition_eq_of_pos {R W r : ℝ} (hR : 0<R) (hW : 0<W) (hr : 0<r) :
    continuumLogTransition R W r=Real.smoothTransition (Real.log (r/R)/W) := by
  unfold continuumLogTransition
  split
  · have hq : 0<r/R := by positivity
    have hq1 : r/R≤1 := (div_le_iff₀ hR).2 (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hq.le hq1) hW.le)]
  · rfl

theorem continuumLogTransition_contDiff {R W : ℝ} (hR : 0<R) (hW : 0<W) :
    ContDiff ℝ ∞ (continuumLogTransition R W) := by
  apply contDiff_iff_contDiffAt.2
  intro r
  by_cases hr : 0<r
  · have h : ContDiffAt ℝ ∞ (fun t : ℝ => Real.log (t/R)/W) r := by
      exact (((contDiff_id.div_const R).contDiffAt.log (by positivity : r/R≠0))).div_const W
    apply (Real.smoothTransition.contDiff.contDiffAt.comp r h).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht
    exact continuumLogTransition_eq_of_pos hR hW ht
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show r<R by linarith)] with t ht
    simp [continuumLogTransition,ht.le]

theorem continuumLogTransition_deriv {R W r : ℝ} (hR : 0<R) (hW : 0<W) (hr : 0<r) :
    deriv (continuumLogTransition R W) r=
      deriv Real.smoothTransition (Real.log (r/R)/W)/(W*r) := by
  have hlog := (Real.hasDerivAt_log (show r/R≠0 by positivity)).comp r ((hasDerivAt_id r).div_const R)
  have harg := hlog.div_const W
  have hCD : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hs := (hCD.differentiable (by simp) (Real.log (r/R)/W)).hasDerivAt.comp r harg
  have he : continuumLogTransition R W =ᶠ[𝓝 r] (fun t => Real.smoothTransition (Real.log (t/R)/W)) := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact continuumLogTransition_eq_of_pos hR hW ht
  have hs' : HasDerivAt (fun t=>Real.smoothTransition (Real.log (t/R)/W)) _ r := hs
  rw [he.deriv_eq,hs'.deriv]
  field_simp [hR.ne',hW.ne',hr.ne']

theorem continuumLogTransition_flat {R W r : ℝ} (hr : r≤R) :
    continuumLogTransition R W r=0 := by simp [continuumLogTransition,hr]

theorem continuumLogTransition_tail {R W r : ℝ} (hR : 0<R) (hW : 0<W)
    (hr : R*Real.exp W≤r) : continuumLogTransition R W r=1 := by
  have hrp : 0<r := (mul_pos hR (Real.exp_pos _)).trans_le hr
  rw [continuumLogTransition_eq_of_pos hR hW hrp]
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hW).2
  simpa using (Real.le_log_iff_exp_le (by positivity : 0<r/R)).2 ((le_div_iff₀ hR).2 (by simpa [mul_comm] using hr))

theorem continuumLogTransition_slope_bound {R W r M : ℝ} (hR : 0<R) (hW : 0<W) (hr : 0<r)
    (hM : ∀ t, |deriv Real.smoothTransition t|≤M) :
    r*|deriv (continuumLogTransition R W) r|≤M/W := by
  rw [continuumLogTransition_deriv hR hW hr,abs_div,abs_of_nonneg (mul_nonneg hW.le hr.le)]
  have he : r*(|deriv Real.smoothTransition (Real.log (r/R)/W)|/(W*r))=
      |deriv Real.smoothTransition (Real.log (r/R)/W)|/W := by field_simp
  rw [he]
  exact div_le_div_of_nonneg_right (hM _) hW.le

end MolecularGround
