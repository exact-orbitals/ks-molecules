module
public import MolecularGround.Analysis.InteriorGradientEstimate
open MeasureTheory Filter Topology Metric
open scoped ENNReal ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S R : Set (EuclideanSpace ℝ ι)} {f g : EuclideanSpace ℝ ι → ℂ}

lemma l2NormOn_mono (h : S ⊆ R) (hf : MemLp f 2 (volume.restrict R)) :
    l2NormOn S f ≤ l2NormOn R f := by
  apply ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
  exact eLpNorm_mono_measure f (Measure.restrict_mono h le_rfl)

lemma l2NormOn_eqOn (hS : MeasurableSet S) (h : Set.EqOn f g S) :
    l2NormOn S f = l2NormOn S g := by
  unfold l2NormOn
  rw [eLpNorm_congr_ae]
  filter_upwards [ae_restrict_mem hS] with x hx using h hx

lemma l2NormOn_add_le (hf : MemLp f 2 (volume.restrict S))
    (hg : MemLp g 2 (volume.restrict S)) :
    l2NormOn S (f+g) ≤ l2NormOn S f+l2NormOn S g := by
  unfold l2NormOn
  rw [← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_lt_top.ne,hg.eLpNorm_lt_top.ne⟩)
  exact eLpNorm_add_le (by norm_num)

lemma l2NormOn_mul_le {M : ℝ} (hS : MeasurableSet S) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ S, ‖f x‖ ≤ M)
    (hf : MemLp (fun x => f x*g x) 2 (volume.restrict S))
    (hg : MemLp g 2 (volume.restrict S)) :
    l2NormOn S (fun x => f x*g x) ≤ M*l2NormOn S g := by
  apply (sq_le_sq₀ (l2NormOn_nonneg _ _) (mul_nonneg hM (l2NormOn_nonneg _ _))).1
  rw [mul_pow,l2NormOn_sq hf,l2NormOn_sq hg,← integral_const_mul]
  apply integral_mono_ae (hf.integrable_norm_pow two_ne_zero)
    ((hg.integrable_norm_pow two_ne_zero).const_mul _)
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) _) (sq_nonneg _)

lemma l2NormOn_list_sum_le (v : List (EuclideanSpace ℝ ι → ℂ))
    (hv : ∀ f ∈ v, MemLp f 2 (volume.restrict S)) :
    l2NormOn S v.sum ≤ (v.map (l2NormOn S)).sum := by
  have hmem (v : List (EuclideanSpace ℝ ι → ℂ))
      (hv : ∀ f ∈ v, MemLp f 2 (volume.restrict S)) :
      MemLp v.sum 2 (volume.restrict S) := by
    induction v with
    | nil => simp
    | cons f v ih => exact (hv f List.mem_cons_self).add (ih fun g hg => hv g (List.mem_cons_of_mem f hg))
  induction v with
  | nil => simp [l2NormOn]
  | cons f v ih =>
    simp only [List.sum_cons,List.map_cons]
    have hv' : ∀ g ∈ v, MemLp g 2 (volume.restrict S) := fun g hg => hv g (List.mem_cons_of_mem f hg)
    exact (l2NormOn_add_le (hv f List.mem_cons_self) (hmem v hv')).trans
      (add_le_add (le_refl _) (ih hv'))
end MolecularGround
