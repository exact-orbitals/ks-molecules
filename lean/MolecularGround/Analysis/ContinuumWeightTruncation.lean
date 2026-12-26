module

public import MolecularGround.Analysis.ContinuumContourWeight
public import Mathlib.Analysis.Calculus.ContDiff.Basic

open Filter
open scoped Topology ContDiff

@[expose] public noncomputable section
namespace MolecularGround

/-- A smooth bounded truncation of any nonnegative logarithmic contour
weight. Unlike a hard minimum it retains the exact derivative bound. -/
def continuumTruncatedLogWeight (μ : ℝ→ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  μ t/(1+μ t/(n+1:ℝ))

theorem continuumTruncatedLogWeight_bounds (μ : ℝ→ℝ) (hμ : ∀ t,0≤μ t) (n : ℕ) (t : ℝ) :
    0≤continuumTruncatedLogWeight μ n t ∧ continuumTruncatedLogWeight μ n t≤n+1 ∧
    continuumTruncatedLogWeight μ n t≤μ t := by
  unfold continuumTruncatedLogWeight
  have hn : 0<(n+1:ℝ) := by positivity
  have hd : 1≤1+μ t/(n+1:ℝ) := by linarith [div_nonneg (hμ t) (show 0≤(n+1:ℝ) by positivity)]
  have hdp : 0<1+μ t/(n+1:ℝ) := by linarith
  refine ⟨div_nonneg (hμ t) hdp.le,?_,div_le_self (hμ t) hd⟩
  apply (div_le_iff₀ hdp).2
  rw [mul_add,mul_one,mul_div_cancel₀ _ hn.ne']
  linarith

theorem continuumTruncatedLogWeight_deriv (μ : ℝ→ℝ) (hm : Differentiable ℝ μ)
    (hμ : ∀ t,0≤μ t) (n : ℕ) (t : ℝ) :
    deriv (continuumTruncatedLogWeight μ n) t=
      deriv μ t/(1+μ t/(n+1:ℝ))^2 := by
  have hn : 0<(n+1:ℝ) := by positivity
  have hd : 0<1+μ t/(n+1:ℝ) := by linarith [div_nonneg (hμ t) hn.le]
  have hD := (hasDerivAt_const t (1:ℝ)).add ((hm t).hasDerivAt.div_const ((n:ℝ)+1))
  have hD' := (hm t).hasDerivAt.div hD hd.ne'
  change HasDerivAt (continuumTruncatedLogWeight μ n) _ t at hD'
  rw [hD'.deriv]
  simp only [Pi.add_apply,zero_add]
  congr 1
  ring

theorem continuumTruncatedLogWeight_deriv_bound (μ : ℝ→ℝ) (hm : Differentiable ℝ μ)
    (hμ : ∀ t,0≤μ t) (n : ℕ) (t : ℝ) :
    |deriv (continuumTruncatedLogWeight μ n) t|≤|deriv μ t| := by
  rw [continuumTruncatedLogWeight_deriv μ hm hμ n t,abs_div,abs_of_nonneg (sq_nonneg (1+μ t/(n+1:ℝ)))]
  apply div_le_self (abs_nonneg _)
  have hd : 1≤1+μ t/(n+1:ℝ) := by linarith [div_nonneg (hμ t) (show 0≤(n+1:ℝ) by positivity)]
  nlinarith

theorem continuumTruncatedLogWeight_contDiff (μ : ℝ→ℝ) (hm : ContDiff ℝ ∞ μ)
    (hμ : ∀ t,0≤μ t) (n : ℕ) : ContDiff ℝ ∞ (continuumTruncatedLogWeight μ n) := by
  unfold continuumTruncatedLogWeight
  exact hm.div (contDiff_const.add (hm.div_const _)) (fun t => ne_of_gt (by have hh := hμ t; positivity))

theorem continuumTruncatedLogWeight_tendsto (μ : ℝ→ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => continuumTruncatedLogWeight μ n t) atTop (𝓝 (μ t)) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (μ t)
  have h' : Tendsto (fun n : ℕ => (1+μ t/(n+1:ℝ))) atTop (𝓝 1) := by
    simpa only [mul_one_div,mul_zero,add_zero] using h.const_add (1:ℝ)
  have h'' : Tendsto (fun n : ℕ => μ t/(1+μ t/(n+1:ℝ))) atTop (𝓝 (μ t/1)) := tendsto_const_nhds.div h' (by norm_num : (1:ℝ)≠0)
  simpa only [continuumTruncatedLogWeight,div_one] using h''

end MolecularGround


namespace MolecularGround

theorem continuumTruncatedLogWeight_deriv_tendsto (μ : ℝ→ℝ) (hm : Differentiable ℝ μ)
    (hμ : ∀ t,0≤μ t) (t : ℝ) :
    Tendsto (fun n : ℕ => deriv (continuumTruncatedLogWeight μ n) t) atTop (𝓝 (deriv μ t)) := by
  simp_rw [continuumTruncatedLogWeight_deriv μ hm hμ]
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (μ t)
  have h' : Tendsto (fun n : ℕ => (1+μ t/(n+1:ℝ))) atTop (𝓝 1) := by
    simpa only [mul_one_div,mul_zero,add_zero] using h.const_add (1:ℝ)
  have h'' : Tendsto (fun n : ℕ => (1+μ t/(n+1:ℝ))^2) atTop (𝓝 (1:ℝ)) := by
    simpa only [one_pow] using h'.pow 2
  have he : Tendsto (fun n : ℕ => deriv μ t/(1+μ t/(n+1:ℝ))^2) atTop (𝓝 (deriv μ t/1)) :=
    tendsto_const_nhds.div h'' (by norm_num)
  simpa only [div_one] using he

end MolecularGround

