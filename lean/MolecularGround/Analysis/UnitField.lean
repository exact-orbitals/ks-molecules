module

public import MolecularGround.Analysis.StateSlices
public import MolecularGround.Analysis.Threshold

/-!
# The force of a nucleus on the electrons

The field `y/|y|³` of a unit charge is the limit of the difference quotients of its potential
(`tendsto_sub_div`). It is injective, so the sum of the forces on all electrons is almost nowhere
zero (`ae_sum_unitField_ne_zero`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- The field of a unit charge at the origin. -/
def unitField (y : R3) : R3 := (‖y‖ ^ 3)⁻¹ • y

lemma norm_unitField (y : R3) : ‖unitField y‖ = ‖y‖⁻¹ ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [unitField]
  · have := norm_ne_zero_iff.2 hy
    rw [unitField, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

lemma unitField_injective : Function.Injective unitField := by
  intro y z h
  have h1 : ‖y‖ = ‖z‖ := by
    have h2 := congrArg norm h
    rw [norm_unitField, norm_unitField] at h2
    exact inv_injective ((sq_eq_sq₀ (by positivity) (by positivity)).1 h2)
  rcases eq_or_ne y 0 with rfl | hy
  · rw [norm_zero] at h1
    exact (norm_eq_zero.1 h1.symm).symm
  · rw [unitField, unitField, ← h1] at h
    exact smul_right_injective R3 (inv_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.2 hy))) h

lemma measurable_unitField : Measurable unitField :=
  (measurable_norm.pow_const 3).inv.smul measurable_id

/-- The forces of a unit charge on the electrons almost never cancel. -/
lemma ae_sum_unitField_ne_zero {n : ℕ} (p : R3) :
    ∀ᵐ x : Config (n + 1), ∑ j, unitField (pos x j - p) ≠ 0 := by
  refine (oneLeaves 0).ae_of_join ?_ fun y => ?_
  · have h : Measurable fun x : Config (n + 1) => ∑ j, unitField (pos x j - p) :=
      Finset.measurable_sum _ fun j _ =>
        measurable_unitField.comp ((continuous_pos j).measurable.sub_const p)
    exact (h (measurableSet_singleton 0)).compl
  · rw [ae_iff]
    refine Set.Subsingleton.measure_zero (fun X hX X' hX' => ?_) _
    simp only [not_not, Set.mem_ofPred_eq] at hX hX'
    rw [← (oneLeaves (n := n) 0).sum_comp, Fintype.sum_sum_type] at hX hX'
    simp only [Division.pos_join_inl, Division.pos_join_inr, Fin.sum_univ_one] at hX hX'
    refine ext_pos fun j => ?_
    rw [Subsingleton.elim j 0]
    exact sub_left_injective (unitField_injective (add_right_cancel (hX.trans hX'.symm)))

/-- The difference quotient of the potential of a unit charge. -/
lemma tendsto_sub_div {y : R3} (hy : y ≠ 0) (i : Fin 3) :
    Tendsto (fun r => r⁻¹ * (1 / ‖y‖ - 1 / ‖y - EuclideanSpace.single i r‖)) (𝓝[>] 0)
      (𝓝 (-unitField y i)) := by
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  let N : ℝ → ℝ := fun r => ‖y - EuclideanSpace.single i r‖
  have hs1 : ∀ r : ℝ, EuclideanSpace.single i r = r • EuclideanSpace.single i (1 : ℝ) := fun r => by
    ext k
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk]
  have hN : Continuous N := by
    have : N = fun r => ‖y - r • EuclideanSpace.single i (1 : ℝ)‖ := funext fun r => by
      rw [← hs1]
    rw [this]
    fun_prop
  have hN0 : N 0 = ‖y‖ := by
    rw [show N 0 = ‖y - EuclideanSpace.single i 0‖ from rfl, hs1, zero_smul, sub_zero]
  have h1 : ∀ r, N r ^ 2 = ‖y‖ ^ 2 - 2 * r * y i + r ^ 2 := fun r => by
    simp only [N]
    rw [norm_sub_sq_real, EuclideanSpace.inner_single_right, PiLp.norm_single, Real.norm_eq_abs,
      sq_abs]
    simp only [conj_trivial]
    ring
  have h2 : ContinuousAt (fun r => (r - 2 * y i) / ((N r + ‖y‖) * (‖y‖ * N r))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [hN0]
    positivity
  have h3 : (0 - 2 * y i) / ((N 0 + ‖y‖) * (‖y‖ * N 0)) = -unitField y i := by
    rw [hN0, unitField]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h4 := h2.tendsto
  rw [h3] at h4
  refine (h4.mono_left nhdsWithin_le_nhds).congr' ?_
  have h5 : ∀ᶠ r in 𝓝[>] 0, N r ≠ 0 :=
    (hN.continuousAt.eventually_ne (by rw [hN0]; exact hy0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h5, self_mem_nhdsWithin] with r hr hr0
  have hr0' : r ≠ 0 := (Set.mem_Ioi.1 hr0).ne'
  have h6 : N r + ‖y‖ ≠ 0 := by positivity
  have h7 := h1 r
  change _ = r⁻¹ * (1 / ‖y‖ - 1 / N r)
  field_simp
  linear_combination -h7

lemma abs_sub_le {y a : R3} {δ : ℝ} (hδ : 0 < δ) (hy : 2 * δ ≤ ‖y‖) (ha : ‖a‖ ≤ δ) :
    |1 / ‖y‖ - 1 / ‖y - a‖| ≤ ‖a‖ * (2 * δ ^ 2)⁻¹ := by
  have h1 : δ ≤ ‖y - a‖ := by linarith [norm_sub_norm_le y a]
  have h2 : 0 < ‖y‖ := by linarith
  have h3 : 0 < ‖y - a‖ := by linarith
  have h4 : 1 / ‖y‖ - 1 / ‖y - a‖ = (‖y - a‖ - ‖y‖) * (‖y‖ * ‖y - a‖)⁻¹ := by field_simp
  rw [h4, abs_mul, abs_of_pos (a := (‖y‖ * ‖y - a‖)⁻¹) (by positivity)]
  refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg a)
  · have := abs_norm_sub_norm_le (y - a) y
    rwa [sub_sub_cancel_left, norm_neg] at this
  · refine inv_anti₀ (by positivity) ?_
    calc 2 * δ ^ 2 = 2 * δ * δ := by ring
      _ ≤ _ := mul_le_mul hy h1 hδ.le h2.le

end MolecularGround
