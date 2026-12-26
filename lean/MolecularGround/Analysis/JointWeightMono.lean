module
public import MolecularGround.Analysis.PairSecondWeight
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace ExteriorWeight

lemma continuous_jointWeight (t b : ℝ) : Continuous (jointWeight t b) :=
  Real.continuous_exp.comp (((continuous_pos (0:Fin 2)).norm.const_mul t).add
    ((continuous_pos (1:Fin 2)).norm.const_mul b))

lemma jointWeight_neg_mul (t b : ℝ) (x : Config 2) :
    jointWeight (-t) (-b) x * jointWeight t b x=1 := by
  unfold jointWeight
  rw [← Real.exp_add,show -t*‖pos x 0‖ + -b*‖pos x 1‖ +
      (t*‖pos x 0‖+b*‖pos x 1‖)=0 by ring,Real.exp_zero]

/-- A joint weight has no zero, so a function with this weight in `L²` is measurable. -/
lemma aeStronglyMeasurable_of_jointWeight {f : Config 2 → ℂ} {t b : ℝ}
    (h : MemLp (fun x => jointWeight t b x • f x) 2 volume) :
    AEStronglyMeasurable f volume := by
  have hm := (continuous_jointWeight (-t) (-b)).aestronglyMeasurable.smul h.aestronglyMeasurable
  convert hm using 1
  funext x
  change f x = jointWeight (-t) (-b) x • (jointWeight t b x • f x)
  rw [smul_smul,jointWeight_neg_mul,one_smul]

/-- Lowering either of the two real weight parameters preserves L². -/
lemma memLp_jointWeight_mono {f : Config 2 → ℂ} {t b t' b' : ℝ}
    (ht : t'≤t) (hb : b'≤b)
    (h : MemLp (fun x => jointWeight t b x • f x) 2 volume) :
    MemLp (fun x => jointWeight t' b' x • f x) 2 volume := by
  refine h.mono ((continuous_jointWeight t' b').aestronglyMeasurable.smul
    (aeStronglyMeasurable_of_jointWeight h)) (ae_of_all _ fun x => ?_)
  simp only [jointWeight,norm_smul,Real.norm_eq_abs,Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (add_le_add
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))) (norm_nonneg _)

lemma memLp_of_jointWeight {f : Config 2 → ℂ} {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (h : MemLp (fun x => jointWeight t b x • f x) 2 volume) : MemLp f 2 volume := by
  simpa [jointWeight] using memLp_jointWeight_mono ht hb h

end ExteriorWeight
end MolecularGround
