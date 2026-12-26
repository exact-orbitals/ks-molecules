module
public import MolecularGround.Analysis.ContinuumCutoffWeightedEstimate
public import MolecularGround.Analysis.ContinuumThresholdLocalTest
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumStretchedLogWeight_le (L a r : ℝ) (ha : 0≤a) :
    continuumStretchedLogWeight L a r≤a*Real.sqrt r := by
  unfold continuumStretchedLogWeight
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((r-L)/L)) ha) (Real.sqrt_nonneg r)
  simpa using h

theorem continuumCutoffDualTest_weighted (u : R3→ℂ) (θ τ : ℝ→ℝ)
    (hθ : Measurable θ) (hτ : Measurable τ) (L a r : ℝ) (hL : 0<L) (ha : 0≤a) (_hr : 0≤r)
    (hu : MemLp u 2 (volume.restrict (ball 0 r))) :
    ∃ hS : MemLp (continuumWeightedSourceRight (continuumStretchedLogWeight L a)
      (continuumThresholdLocalTest u θ τ r)) 2 volume,
      ‖hS.toLp _‖≤Real.sqrt r*Real.exp (a*Real.sqrt r)*l2NormOn (ball 0 r) u := by
  let g := continuumThresholdLocalTest u θ τ r
  let ν := continuumStretchedLogWeight L a
  let B := Real.sqrt r*Real.exp (a*Real.sqrt r)
  have hB : 0≤B := by unfold B;positivity
  have hg := continuumThresholdLocalTest_memLp u θ τ hθ hτ r hu
  have hm : AEStronglyMeasurable (continuumWeightedSourceRight ν g) volume := by
    unfold continuumWeightedSourceRight
    have hν := (continuumStretchedLogWeight_contDiff (a:=a) hL).continuous
    exact ((Real.continuous_sqrt.comp continuous_norm).aestronglyMeasurable.mul
      (Real.continuous_exp.comp (hν.comp continuous_norm)).aestronglyMeasurable).mul hg.aestronglyMeasurable.norm
  have hP : ∀ x : R3,‖continuumWeightedSourceRight ν g x‖≤B*‖g x‖ := by
    intro x
    unfold continuumWeightedSourceRight
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : x∈ball (0:R3) r
    · have hx' : ‖x‖≤r := (by simpa [mem_ball,dist_zero_right] using hx : ‖x‖<r).le
      have hE : Real.exp (ν ‖x‖)≤Real.exp (a*Real.sqrt r) := Real.exp_le_exp.mpr
        ((continuumStretchedLogWeight_le L a ‖x‖ ha).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx') ha))
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt hx') hE (Real.exp_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
    · have h0 : g x=0 := by simp [g,continuumThresholdLocalTest,hx]
      simp [h0]
  have hS : MemLp (continuumWeightedSourceRight ν g) 2 volume := hg.of_le_mul (c:=B) hm (Eventually.of_forall hP)
  refine ⟨hS,?_⟩
  have hN : ‖hS.toLp _‖≤B*‖hg.toLp _‖ := by
    have hSq : ‖hS.toLp _‖^2≤(B*‖hg.toLp _‖)^2 := by
      rw [Lp.norm_toLp,Lp.norm_toLp,toReal_eLpNorm_sq hS,mul_pow,toReal_eLpNorm_sq hg,←integral_const_mul]
      apply integral_mono_ae (hS.integrable_norm_pow two_ne_zero) ((hg.integrable_norm_pow two_ne_zero).const_mul _)
      filter_upwards [] with x
      rw [←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hP x) _
    exact le_of_sq_le_sq hSq (mul_nonneg hB (norm_nonneg _))
  refine hN.trans (mul_le_mul_of_nonneg_left ?_ hB)
  have hE : Real.sqrt (∫ x in ball (0:R3) r,‖u x‖^2)=l2NormOn (ball 0 r) u := by
    rw [←l2NormOn_sq hu,Real.sqrt_sq (l2NormOn_nonneg _ _)]
  rw [←hE]
  exact continuumThresholdLocalTest_norm u θ τ hθ hτ r hu

end MolecularGround
