module
public import MolecularGround.Analysis.FiniteSpanWitness
public import MolecularGround.Analysis.Division
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Supremum of the admitted nonnegative exponential weights in the first electron. -/
def marginalRate (u : Config 2 → ℂ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | r ≠ ⊤ ∧ MemLp (fun x => Real.exp (r.toReal * ‖pos x 0‖) • u x) 2 volume}

lemma marginalRate_le_of_mem {u : Config 2 → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : MemLp (fun x => Real.exp (r*‖pos x 0‖) • u x) 2 volume) :
    ENNReal.ofReal r ≤ marginalRate u := by
  apply le_sSup
  exact ⟨ENNReal.ofReal_ne_top,by simpa only [ENNReal.toReal_ofReal hr] using h⟩

lemma memLp_marginal_of_le {u : Config 2 → ℂ} {r s : ℝ} (hrs : r ≤ s)
    (hu : MemLp u 2 volume) (h : MemLp (fun x => Real.exp (s*‖pos x 0‖) • u x) 2 volume) :
    MemLp (fun x => Real.exp (r*‖pos x 0‖) • u x) 2 volume := by
  refine h.mono ((Real.continuous_exp.comp ((continuous_pos (0:Fin 2)).norm.const_mul r)).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [norm_smul,Real.norm_eq_abs,Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by gcongr)) (norm_nonneg _)

lemma memLp_marginal_of_lt_rate {u : Config 2 → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hu : MemLp u 2 volume) (h : ENNReal.ofReal r < marginalRate u) :
    MemLp (fun x => Real.exp (r*‖pos x 0‖) • u x) 2 volume := by
  obtain ⟨s,hs,hlt⟩ := lt_sSup_iff.1 h
  have hto : r ≤ s.toReal := by
    have hle := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hs.1).2 hlt.le
    rwa [ENNReal.toReal_ofReal hr] at hle
  exact memLp_marginal_of_le hto hu hs.2

lemma marginalRate_positive_of_weight {u : Config 2 → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : MemLp u 2 volume) (h : MemLp (fun x => Real.exp (r*‖x‖) • u x) 2 volume) :
    0 < marginalRate u := by
  refine (ENNReal.ofReal_pos.2 hr).trans_le (marginalRate_le_of_mem hr.le ?_)
  refine h.mono ((Real.continuous_exp.comp ((continuous_pos (0:Fin 2)).norm.const_mul r)).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [norm_smul,Real.norm_eq_abs,Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (norm_pos_le x 0) hr.le)) (norm_nonneg _)

/-- For each fixed exponent, admitted functions are a linear space. -/
def marginalSpace (r : ℝ) : Submodule ℂ (Config 2 → ℂ) where
  carrier := {u | MemLp (fun x => Real.exp (r*‖pos x 0‖) • u x) 2 volume}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv => by
    change MemLp (fun x => Real.exp (r*‖pos x 0‖) • (u x+v x)) 2 volume
    exact (hu.add hv).ae_eq (ae_of_all _ fun x => (smul_add _ _ _).symm)
  smul_mem' := fun c u hu => by
    change MemLp (fun x => Real.exp (r*‖pos x 0‖) • (c*u x)) 2 volume
    exact (hu.const_mul c).ae_eq (ae_of_all _ fun x => mul_smul_comm _ _ _)

end MolecularGround
