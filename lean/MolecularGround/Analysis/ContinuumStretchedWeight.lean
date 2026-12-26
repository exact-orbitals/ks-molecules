module

public import MolecularGround.Analysis.QuantitativeInteriorCutoff

open Filter
open scoped ContDiff Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Smooth stretched-exponential logarithmic weight, flat on the physical
inner region. Its coefficient is chosen below the exact derivative margin. -/
def continuumStretchedLogWeight (L a : ℝ) (r : ℝ) : ℝ :=
  a*Real.smoothTransition ((r-L)/L)*Real.sqrt r

theorem continuumStretchedLogWeight_nonneg (L a : ℝ) (ha : 0≤a) (r : ℝ) :
    0≤continuumStretchedLogWeight L a r := by
  unfold continuumStretchedLogWeight
  have hs := Real.smoothTransition.nonneg ((r-L)/L)
  positivity

theorem continuumStretchedLogWeight_flat {L a r : ℝ} (hL : 0<L) (hr : r≤L) :
    continuumStretchedLogWeight L a r=0 := by
  unfold continuumStretchedLogWeight
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) hL.le)]
  ring

theorem continuumStretchedLogWeight_tail {L a r : ℝ} (hL : 0<L) (hr : 2*L≤r) :
    continuumStretchedLogWeight L a r=a*Real.sqrt r := by
  unfold continuumStretchedLogWeight
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hL).2 (by linarith)),mul_one]

theorem continuumStretchedLogWeight_contDiff {L a : ℝ} (hL : 0<L) :
    ContDiff ℝ ∞ (continuumStretchedLogWeight L a) := by
  apply contDiff_iff_contDiffAt.2
  intro r
  by_cases hr : 0<r
  · have hs : ContDiffAt ℝ ∞ (Real.sqrt : ℝ→ℝ) r := contDiff_id.contDiffAt.sqrt (ne_of_gt hr)
    unfold continuumStretchedLogWeight
    exact (contDiff_const.contDiffAt.mul (Real.smoothTransition.contDiff.contDiffAt.comp r
      ((contDiff_id.sub contDiff_const).div_const L).contDiffAt)).mul hs
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show r<L by linarith)] with t ht
    exact continuumStretchedLogWeight_flat hL ht.le

theorem continuumStretchedLogWeight_deriv {L a r : ℝ} (hL : 0<L) (hr : 0<r) :
    deriv (continuumStretchedLogWeight L a) r =
      a*(deriv Real.smoothTransition ((r-L)/L)/L*Real.sqrt r+
        Real.smoothTransition ((r-L)/L)/(2*Real.sqrt r)) := by
  have hd := ((hasDerivAt_id r).sub_const L).div_const L
  have hCD : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hs := (hCD.differentiable (by simp) ((r-L)/L)).hasDerivAt.comp r hd
  have h := (hs.mul (Real.hasDerivAt_sqrt (ne_of_gt hr))).const_mul a
  have hh : HasDerivAt (continuumStretchedLogWeight L a) _ r := h.congr_of_eventuallyEq (Eventually.of_forall (fun x => by simp [continuumStretchedLogWeight,mul_assoc]))
  rw [hh.deriv]
  simp only [Function.comp_apply,Pi.mul_apply,id]
  ring

theorem continuumStretchedLogWeight_deriv_bound {L a M r : ℝ}
    (hL : 0<L) (ha : 0≤a) (hM : 0≤M)
    (hMd : ∀ t, |deriv Real.smoothTransition t|≤M) (hr : L≤r) :
    |deriv (continuumStretchedLogWeight L a) r| *Real.sqrt r≤a*(2*M+1/2) := by
  have hrp : 0<r := hL.trans_le hr
  have hs : 0<Real.sqrt r := Real.sqrt_pos.2 hrp
  by_cases hTail : 2*L<r
  · have he : continuumStretchedLogWeight L a =ᶠ[𝓝 r] (fun t => a*Real.sqrt t) := by
      filter_upwards [lt_mem_nhds hTail] with t ht
      exact continuumStretchedLogWeight_tail hL ht.le
    rw [he.deriv_eq,((Real.hasDerivAt_sqrt hrp.ne').const_mul a).deriv,abs_mul,abs_of_nonneg ha,
      abs_of_nonneg (by positivity : 0≤1/(2*Real.sqrt r))]
    have hS : a*(1/(2*Real.sqrt r))*Real.sqrt r=a/2 := by field_simp
    rw [hS]
    nlinarith [mul_nonneg ha hM]
  · rw [continuumStretchedLogWeight_deriv hL hrp,abs_mul,abs_of_nonneg ha]
    let t := (r-L)/L
    have hStep : |Real.smoothTransition t|≤1 := by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
    have hA := abs_add_le (deriv Real.smoothTransition t/L*Real.sqrt r)
      (Real.smoothTransition t/(2*Real.sqrt r))
    rw [abs_mul,abs_div,abs_of_nonneg hL.le,abs_of_nonneg hs.le,abs_div,abs_of_nonneg (by positivity : 0≤2*Real.sqrt r)] at hA
    have hA' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA ha) hs.le
    have hB := mul_le_mul_of_nonneg_right (hMd t) (show 0≤r/L by positivity)
    have hC : r/L≤2 := (div_le_iff₀ hL).2 (le_of_not_gt hTail)
    have hD := mul_le_mul_of_nonneg_left hC hM
    have hS := Real.sq_sqrt hrp.le
    calc
      _ ≤ a*(|deriv Real.smoothTransition t|/L*Real.sqrt r+|Real.smoothTransition t|/(2*Real.sqrt r))*Real.sqrt r := hA'
      _ = a*(|deriv Real.smoothTransition t| *(r/L)+|Real.smoothTransition t|/2) := by
        field_simp
        rw [hS]
        ring
      _ ≤ a*(2*M+1/2) := mul_le_mul_of_nonneg_left (by linarith [hB,hD,hStep]) ha

end MolecularGround
