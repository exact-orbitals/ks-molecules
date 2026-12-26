module
public import MolecularGround.Analysis.ContinuumCutoffDifferenceNorm
public import MolecularGround.Analysis.ContinuumFixedThresholdRamp
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumEdgeCutoff (S : ℝ) (r : ℝ) : ℝ := 1-continuumFixedRamp (S/2) (3*S/4) 1 r

theorem continuumEdgeCutoff_properties (S M R : ℝ) (hS : 0<S) (hM : 0≤M)
    (hMd : ∀ r,|deriv Real.smoothTransition r|≤M) (hR : R≤S/2) :
    let φ := continuumEdgeCutoff S
    ContDiff ℝ ∞ φ ∧ IsBoundedSmooth (fun x : R3=>φ ‖x‖) ∧
    (∀ r<R,deriv φ r=0) ∧ (∀ r≥S,φ r=0 ∧ deriv φ r=0) ∧
    (∀ r≤S/2,φ r=1) ∧
    (∀ r,deriv φ r≠0 → S/2≤r ∧ r≤3*S/4) ∧
    (∀ r,|deriv φ r|≤4*M/S) := by
  intro φ
  have hs : S/2<3*S/4 := by linarith
  have hSmooth : ContDiff ℝ ∞ φ := contDiff_const.sub (continuumFixedRamp_smooth _ _ _)
  have hleft (r : ℝ) (hr : r≤S/2) : φ r=1 := by
    unfold φ continuumEdgeCutoff
    rw [continuumFixedRamp_left hs hr,sub_zero]
  have hright (r : ℝ) (hr : 3*S/4≤r) : φ r=0 := by
    unfold φ continuumEdgeCutoff
    rw [continuumFixedRamp_right hs hr,sub_self]
  have hleftD (r : ℝ) (hr : r≤S/2) : deriv φ r=0 :=
    continuumDeriv_flat_left φ hSmooth _ _ r hleft hr
  have hrightD (r : ℝ) (hr : 3*S/4≤r) : deriv φ r=0 :=
    continuumDeriv_flat_right φ hSmooth _ _ r hright hr
  have hB (r : ℝ) : |φ r|≤1 := by
    obtain ⟨h₁,h₂⟩ := continuumFixedRamp_range_pos (a:=S/2) (b:=3*S/4) (c:=1) (by norm_num) r
    unfold φ continuumEdgeCutoff
    exact abs_le.2 ⟨by linarith,by linarith⟩
  have hd (r : ℝ) : |deriv φ r|≤4*M/S := by
    have hh : deriv φ r= -deriv (continuumFixedRamp (S/2) (3*S/4) 1) r := by
      unfold φ continuumEdgeCutoff
      have h := (hasDerivAt_const r (1:ℝ)).sub (((continuumFixedRamp_smooth (S/2) (3*S/4) 1).differentiable (by simp) r).hasDerivAt)
      simp
    rw [hh,abs_neg]
    have h := continuumFixedRamp_deriv_bound (c:=1) hs hMd r
    convert h using 1
    rw [abs_one,one_mul]
    field_simp [hS.ne']
    ring
  refine ⟨hSmooth,continuumRadialProfile_boundedSmooth φ hSmooth (S/2) (4*M/S) 1 (by positivity) (by positivity)
    (fun r hr=> (hleft r hr.le).trans (hleft 0 (by positivity)).symm) hd hB,
    fun r hr=>hleftD r (hr.le.trans hR),
    fun r hr=>⟨hright r (by linarith),hrightD r (by linarith)⟩,hleft,?_,hd⟩
  intro r hr
  exact ⟨le_of_not_gt fun h=>hr (hleftD r h.le),le_of_not_gt fun h=>hr (hrightD r h.le)⟩

end MolecularGround
