module

public import MolecularGround.Fractional.TrimerCenteredTrialUpper

/-! On the actual comparison window, the shift of the neutral decay rate
costs a vanishing relative error. For the ion it only improves the upper bound. -/

open MeasureTheory Filter Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} {g : EquilateralTrimer D}

def PhysicalPair.neutralRate (P : PhysicalPair g) :=
  √(2*(P.ion.energy-P.neutral.energy))

def PhysicalPair.ionRate (P : PhysicalPair g) :=
  √(2*((groundEnergy g.molecule 1).toReal-P.ion.energy))

lemma eventually_rates {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g),
      1/2 ≤ P.neutralRate ∧ P.neutralRate^2 / 2 = P.ion.energy-P.neutral.energy ∧
      |P.neutralRate-1| *D ≤ ε ∧ 1 ≤ P.ionRate := by
  obtain ⟨D₀,hD₀,h⟩ := ionization_energy_bounds (ε := min (ε/2) (1/4)) (by positivity)
  filter_upwards [eventually_ge_atTop D₀,eventually_ge_atTop 1] with D hd hD g P
  obtain ⟨E,he,h₁,h₂⟩ := h D hd g
  have hn := EReal.coe_eq_coe_iff.mp ((he 3).trans P.hn.1.2.symm)
  have hi := EReal.coe_eq_coe_iff.mp ((he 2).trans P.hi.1.2.symm)
  rw [hi,hn] at h₂
  rw [hi] at h₁
  have hp : 0 < D := by linarith
  have hc := div_le_div_of_nonneg_right (min_le_right (ε/2) (1/4:ℝ)) hp.le
  have hc' : 1/4/D ≤ (1:ℝ)/4 := (div_le_iff₀ hp).mpr (by linarith)
  have hj : 1/4 ≤ P.ion.energy-P.neutral.energy := by linarith [(abs_le.mp h₂).1]
  have hk : P.neutralRate^2 = 2*(P.ion.energy-P.neutral.energy) :=
    sq_sqrt (by linarith)
  have hk₀ : 0 ≤ P.neutralRate := sqrt_nonneg _
  refine ⟨by nlinarith,by linarith,?_,?_⟩
  · have ha : |P.neutralRate-1| ≤ |P.neutralRate^2-1| := by
      rw [show P.neutralRate^2 - 1 = (P.neutralRate - 1) * (P.neutralRate + 1) by ring]
      rw [abs_mul,abs_of_nonneg (show 0 ≤ P.neutralRate+1 by linarith)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have hh : |P.neutralRate^2-1| ≤ ε/D := by
      have h₃ := div_le_div_of_nonneg_right (min_le_left (ε/2) (1/4:ℝ)) hp.le
      have he' : ε/D = 2*(ε/2/D) := by ring
      rw [abs_le];constructor <;> linarith [(abs_le.mp h₂).1,(abs_le.mp h₂).2]
    exact (le_div_iff₀ hp).mp (ha.trans hh)
  have h₃ : (1:ℝ)/4/D ≤ 1/D := div_le_div_of_nonneg_right (by norm_num) hp.le
  unfold PhysicalPair.ionRate
  rw [← he 1,EReal.toReal_coe]
  have hx : 1 ≤ 2*(E 1-P.ion.energy) := by linarith [(abs_le.mp h₁).1]
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

lemma shifted_exponent_bound {κ r : ℝ} (hk : 1/2 ≤ κ) (hr : 1 ≤ r) :
    |-κ*r + log r * (κ⁻¹-1) + r| ≤ 3*|κ-1| *r := by
  have hp : 0 < κ := by linarith
  have hi : |κ⁻¹-1| ≤ 2 * |κ-1| := by
    rw [show κ⁻¹-1 = (1-κ)/κ by field_simp,abs_div,abs_of_pos hp,
      abs_sub_comm (1:ℝ),div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hk (abs_nonneg (κ-1))]
  rw [show -κ*r + log r * (κ⁻¹-1) + r = (1-κ)*r + log r * (κ⁻¹-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ r by linarith),abs_of_nonneg (log_nonneg hr),
    abs_sub_comm (1:ℝ)]
  have hl : log r ≤ r := by linarith [log_le_sub_one_of_pos (show 0 < r by linarith)]
  linarith [mul_le_mul hl hi (abs_nonneg _) (by linarith : 0 ≤ r)]

lemma window_dist (hD : 4 ≤ D) (hg : ∀ i, ‖g.position i‖ ≤ D)
    {x : R3} (hx : x ∈ middleWindow g) (i : Fin 3) :
    1 ≤ dist x (g.position i) ∧ dist x (g.position i) ≤ 13*D := by
  refine ⟨by linarith [hx.2 i],?_⟩
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hx.1,hg i])

theorem eventually_shifted_weights {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g)
      (r : ℝ), 1 ≤ r → r ≤ 13*D →
      |exp (-P.neutralRate*r) * r^(P.neutralRate⁻¹-1) - exp (-r)| ≤ ε * exp (-r) ∧
      exp (-P.ionRate*r) * r^(P.ionRate⁻¹-1) ≤ exp (-r) := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (continuous_exp.continuousAt (x := (0:ℝ))) ε hε
  filter_upwards [eventually_rates (ε := δ/40) (by positivity)] with D hh g P r hr hr'
  obtain ⟨hk,_,h₀,hi⟩ := hh g P
  have hp : 0 < r := by linarith
  rw [rpow_def_of_pos hp,rpow_def_of_pos hp,← exp_add,← exp_add]
  constructor
  · let q := -P.neutralRate*r + log r * (P.neutralRate⁻¹-1)
    have he : |q+r| < δ := by
      refine lt_of_le_of_lt (shifted_exponent_bound hk hr) ?_
      linarith [mul_le_mul_of_nonneg_left hr' (abs_nonneg (P.neutralRate-1))]
    have hl : |exp (q+r)-1| < ε := by
      simpa only [Real.dist_eq,exp_zero] using h (x := q+r) (by simpa [Real.dist_eq] using he)
    have hm := mul_le_mul_of_nonneg_right hl.le (exp_pos (-r)).le
    rw [← abs_of_pos (exp_pos (-r))] at hm
    rw [← abs_mul,sub_mul,← exp_add,add_neg_cancel_right,one_mul,abs_of_pos (exp_pos _)] at hm
    exact hm
  apply exp_le_exp.mpr
  have hneg : P.ionRate⁻¹-1 ≤ 0 := sub_nonpos.mpr (inv_le_one_of_one_le₀ hi)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (log_nonneg hr) hneg]

end MolecularGround.Fractional.Trimer
