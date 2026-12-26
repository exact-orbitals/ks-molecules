module

public import MolecularGround.Analysis.ContinuumWeightTruncation
public import MolecularGround.Analysis.ContinuumWeightedSource

open MeasureTheory Filter
open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumTruncatedSource_memLp (μ : ℝ→ℝ) (hm : ContDiff ℝ ∞ μ)
    (hμ : ∀ t,0≤μ t) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight μ s) 2 volume) (n : ℕ) :
    MemLp (continuumWeightedSourceRight (continuumTruncatedLogWeight μ n) s) 2 volume := by
  let a : R3→ℝ := fun x => Real.exp (continuumTruncatedLogWeight μ n ‖x‖-μ ‖x‖)
  have ha : Measurable a := by
    have hμc := hm.continuous
    have hμnc := (continuumTruncatedLogWeight_contDiff μ hm hμ n).continuous
    unfold a
    fun_prop
  have hEq : continuumWeightedSourceRight (continuumTruncatedLogWeight μ n) s =
      (fun x => a x * continuumWeightedSourceRight μ s x) := by
    funext x
    unfold a continuumWeightedSourceRight
    rw [Real.exp_sub]
    field_simp [Real.exp_ne_zero]
  rw [hEq]
  apply hS.of_le_mul (c:=1) (ha.aestronglyMeasurable.mul hS.aestronglyMeasurable)
  filter_upwards [] with x
  have hab : 0≤a x := Real.exp_nonneg _
  have ha1 : a x≤1 := by
    unfold a
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact sub_nonpos.2 (continuumTruncatedLogWeight_bounds μ hμ n ‖x‖).2.2
  change ‖a x*continuumWeightedSourceRight μ s x‖≤_
  rw [norm_mul,Real.norm_of_nonneg hab,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ha1

theorem continuumTruncatedSource_norm_le (μ : ℝ→ℝ) (hm : ContDiff ℝ ∞ μ)
    (hμ : ∀ t,0≤μ t) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight μ s) 2 volume) (n : ℕ) :
    ‖(continuumTruncatedSource_memLp μ hm hμ s hS n).toLp _‖≤‖hS.toLp _‖ := by
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply ENNReal.toReal_mono hS.eLpNorm_ne_top
  apply eLpNorm_mono_ae
  · exact (continuumTruncatedSource_memLp μ hm hμ s hS n).aestronglyMeasurable
  · filter_upwards [] with x
    unfold continuumWeightedSourceRight
    simp only [Real.norm_of_nonneg (by positivity : 0≤Real.sqrt ‖x‖*Real.exp (μ ‖x‖)*‖s x‖),
      Real.norm_of_nonneg (by positivity : 0≤Real.sqrt ‖x‖*Real.exp (continuumTruncatedLogWeight μ n ‖x‖)*‖s x‖)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (continuumTruncatedLogWeight_bounds μ hμ n ‖x‖).2.2)
      (Real.sqrt_nonneg _)) (norm_nonneg _)

end MolecularGround

