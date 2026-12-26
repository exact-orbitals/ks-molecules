module
public import MolecularGround.Analysis.QuantitativeInteriorCutoff
public import MolecularGround.Analysis.ContinuumFredholmPhase
open Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumFixedRamp (a b c : ℝ) (r : ℝ) : ℝ :=
  c*Real.smoothTransition ((r-a)/(b-a))

theorem continuumFixedRamp_smooth (a b c : ℝ) : ContDiff ℝ ∞ (continuumFixedRamp a b c) := by
  unfold continuumFixedRamp
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem continuumFixedRamp_left {a b c r : ℝ} (hab : a<b) (hr : r≤a) :
    continuumFixedRamp a b c r=0 := by
  unfold continuumFixedRamp
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) (sub_nonneg.mpr hab.le)),mul_zero]

theorem continuumFixedRamp_right {a b c r : ℝ} (hab : a<b) (hr : b≤r) :
    continuumFixedRamp a b c r=c := by
  unfold continuumFixedRamp
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)),mul_one]

theorem continuumFixedRamp_deriv {a b c r : ℝ} :
    deriv (continuumFixedRamp a b c) r=c*deriv Real.smoothTransition ((r-a)/(b-a))/(b-a) := by
  have ha := ((hasDerivAt_id r).sub_const a).div_const (b-a)
  have hCD : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := ((hCD.differentiable (by simp) ((r-a)/(b-a))).hasDerivAt.comp r ha).const_mul c
  have h' : HasDerivAt (continuumFixedRamp a b c) _ r := h
  rw [h'.deriv]
  ring

theorem continuumFixedRamp_deriv_bound {a b c M : ℝ} (hab : a<b)
    (hMd : ∀ x,|deriv Real.smoothTransition x|≤M) (r : ℝ) :
    |deriv (continuumFixedRamp a b c) r|≤|c| *M/(b-a) := by
  rw [continuumFixedRamp_deriv,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr hab.le)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hMd _) (abs_nonneg _)) (sub_nonneg.mpr hab.le)

theorem continuumFixedRamp_range_pos {a b c : ℝ} (hc : 0≤c) (r : ℝ) :
    0≤continuumFixedRamp a b c r ∧ continuumFixedRamp a b c r≤c := by
  unfold continuumFixedRamp
  exact ⟨mul_nonneg hc (Real.smoothTransition.nonneg _), mul_le_of_le_one_right hc (Real.smoothTransition.le_one _)⟩

theorem continuumFixedRamp_range_neg {a b c : ℝ} (hc : c≤0) (r : ℝ) :
    c≤continuumFixedRamp a b c r ∧ continuumFixedRamp a b c r≤0 := by
  unfold continuumFixedRamp
  exact ⟨by nlinarith [mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one ((r-a)/(b-a))) hc],
    mul_nonpos_of_nonpos_of_nonneg hc (Real.smoothTransition.nonneg _)⟩

theorem continuumFixedRamp_deriv_left {a b c r : ℝ} (hab : a<b) (hr : r≤a) :
    deriv (continuumFixedRamp a b c) r=0 :=
  continuumDeriv_flat_left _ (continuumFixedRamp_smooth a b c) a 0 r (fun _ hr=>continuumFixedRamp_left hab hr) hr

theorem continuumFixedRamp_deriv_right {a b c r : ℝ} (hab : a<b) (hr : b≤r) :
    deriv (continuumFixedRamp a b c) r=0 :=
  continuumDeriv_flat_right _ (continuumFixedRamp_smooth a b c) b c r (fun _ hr=>continuumFixedRamp_right hab hr) hr

end MolecularGround
