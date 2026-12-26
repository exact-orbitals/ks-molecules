module
public import MolecularGround.Analysis.AffineBallScaling
public import MolecularGround.Analysis.LocalL2Arithmetic
open MeasureTheory Set Metric Filter
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def continuumUnitBallNorm : ℝ := l2NormOn (ball (0:R3) 1) (fun _=> (1:ℂ))

/-- The normalized local L² bound for a bounded function has a constant
independent of radius and center. -/
theorem continuumPlateau_ball_norm_bound (y : R3) (s : ℝ) (hs : 0<s)
    (u : R3→ℂ) (hu : MemLp u 2 (volume.restrict (ball y s)))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x∈ball y s,‖u x‖ ≤ M) :
    s^(-(3:ℝ)/2)*l2NormOn (ball y s) u ≤ M*continuumUnitBallNorm := by
  let g : R3→ℂ := fun _=>1
  letI : IsFiniteMeasure (volume.restrict (ball y s)) := ⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hg : MemLp g 2 (volume.restrict (ball y s)) := memLp_const _
  have hprod : MemLp (fun x=>u x*g x) 2 (volume.restrict (ball y s)) := by simpa [g] using hu
  have h := l2NormOn_mul_le measurableSet_ball hM hb hprod hg
  simp only [g,mul_one] at h
  have hScale := ballAffine_l2Norm y hs (f:=g) continuous_const
  have hScale' : continuumUnitBallNorm=s^(-(3:ℝ)/2)*l2NormOn (ball y s) g := by
    simpa [g,continuumUnitBallNorm] using hScale
  rw [hScale']
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le (-(3:ℝ)/2))
  simpa only [mul_left_comm (s^(-(3:ℝ)/2)) M] using hm

end MolecularGround
