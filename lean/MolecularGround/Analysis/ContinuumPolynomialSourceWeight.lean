module
public import MolecularGround.Analysis.ContinuumWeightedTestGenerators
public import MolecularGround.Analysis.ContinuumThresholdMass
open MeasureTheory Filter
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPolynomialSource_memLp (μ : ℝ→ℝ) (hμ : Continuous μ)
    (hB : ∀ r≥0,Real.exp (μ r)≤1+r) (g : R3→ℂ) (hg : MemLp g 2 volume)
    (hP : MemLp (fun x=>(Real.sqrt ‖x‖*(1+‖x‖))*‖g x‖) 2 volume) :
    MemLp (continuumWeightedSourceRight μ g) 2 volume ∧
    MemLp (continuumWeightedSourceRight (fun _=>0) g) 2 volume := by
  have hm : AEStronglyMeasurable (continuumWeightedSourceRight μ g) volume :=
    ((Real.continuous_sqrt.comp continuous_norm).aestronglyMeasurable.mul ((Real.continuous_exp.comp (hμ.comp continuous_norm)).aestronglyMeasurable)).mul hg.norm.aestronglyMeasurable
  constructor
  · apply hP.mono' hm
    filter_upwards [] with x
    unfold continuumWeightedSourceRight
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _ (norm_nonneg _)) (Real.sqrt_nonneg _)) (norm_nonneg _)
  · apply hP.mono' (show AEStronglyMeasurable (continuumWeightedSourceRight (fun _=>0) g) volume from
      ((Real.continuous_sqrt.comp continuous_norm).aestronglyMeasurable.mul ((Real.continuous_exp.comp (continuous_const.comp continuous_norm)).aestronglyMeasurable)).mul hg.norm.aestronglyMeasurable)
    filter_upwards [] with x
    unfold continuumWeightedSourceRight
    rw [Real.exp_zero,mul_one,Real.norm_of_nonneg (by positivity)]
    have hh : 1≤1+‖x‖ := by linarith [norm_nonneg x]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg ‖x‖)) (norm_nonneg (g x))]

end MolecularGround
