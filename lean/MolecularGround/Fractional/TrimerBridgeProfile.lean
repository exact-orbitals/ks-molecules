module

public import MolecularGround.Fractional.TrimerBridgeTrial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The limiting longitudinal bridge integral and its strict margin. -/

open MeasureTheory Filter Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

def longitudinalProfile (l : ℝ) :=
  2*cosh (2*l) / (cosh (2*l) + 49/100)^2

private def A : ℝ := 1 - (1+49/100)⁻¹ ^ 2

private def major (l : ℝ) := 2 / cosh (2*l) - 2*A / cosh (2*l)^2

private def prim (l : ℝ) := 2*arctan (exp (2*l)) + 2*A / (1+exp (2*l)^2)

private theorem major_le (l : ℝ) :
    longitudinalProfile l ≤ major l := by
  unfold longitudinalProfile major
  generalize hz : cosh (2*l) = z
  have h : 1 ≤ z := hz ▸ one_le_cosh _
  have hp : 0 < z := by linarith
  have h₂ : 0 ≤ z^2 - z := by nlinarith
  unfold A
  field_simp
  linarith

private theorem major_integrable : Integrable major := by
  refine (integrable_inv_one_add_sq.const_mul (2:ℝ)).mono_nonneg ?_ ?_ ?_
  · have h : Continuous major := by
      unfold major
      exact (continuous_const.div (continuous_cosh.comp (by fun_prop)) (fun _ =>
        (cosh_pos _).ne')).sub (continuous_const.div ((continuous_cosh.comp (by fun_prop)).pow 2)
          (fun _ => pow_ne_zero _ (cosh_pos _).ne'))
    exact h.aestronglyMeasurable
  · refine ae_of_all _ fun l => le_trans ?_ (major_le l)
    unfold longitudinalProfile
    have := cosh_pos (2*l)
    positivity
  refine ae_of_all _ fun l => ?_
  have hs : l^2 ≤ sinh l ^ 2 := by
    rcases le_total 0 l with h|h
    · exact pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) _
    have h' := self_le_sinh_iff.mpr (neg_nonneg.mpr h)
    rw [sinh_neg] at h'
    nlinarith
  have hc : 1+l^2 ≤ cosh (2*l) := by rw [cosh_two_mul];nlinarith [one_le_cosh l]
  unfold major
  have hp : 0 ≤ A := by norm_num [A]
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hc

set_option maxHeartbeats 800000 in
private theorem prim_deriv (l : ℝ) : HasDerivAt prim (major l) l := by
  have he := ((hasDerivAt_id' l).const_mul (2:ℝ)).exp
  have ha := ((hasDerivAt_arctan' _).comp l he).const_mul (2:ℝ)
  have hb := (hasDerivAt_const l (2*A)).div (((he.pow 2).const_add 1)) (by simp only [Pi.pow_apply]; positivity)
  convert ha.add hb using 1
  · rfl
  unfold major
  rw [cosh_eq,exp_neg]
  dsimp
  field_simp
  ring

private theorem major_integral : (∫ l, major l) = π - 2*A := by
  refine integral_of_hasDerivAt_of_tendsto (m := 2*A) (n := π) prim_deriv major_integrable ?_ ?_
  · have h : Tendsto (fun l : ℝ => exp (2*l)) atBot (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0:ℝ)<2))
    have ha := (continuous_arctan.tendsto 0).comp h
    unfold prim
    simpa [prim,Function.comp_def] using (ha.const_mul 2).add
      (tendsto_const_nhds (x := 2*A) |>.div ((h.pow 2).const_add 1) (by norm_num))
  have h : Tendsto (fun l : ℝ => exp (2*l)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have ha := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp h
  have hb := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1:ℝ)
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h))
  unfold prim
  simpa [Function.comp_def,div_eq_mul_inv,show (2:ℝ)*(π * 2⁻¹) = π by ring] using (ha.const_mul 2).add (hb.const_mul (2*A))

theorem longitudinalProfile_integrable : Integrable longitudinalProfile := by
  refine major_integrable.mono_nonneg ?_ ?_ (ae_of_all _ major_le)
  · have h : Continuous longitudinalProfile := by
      unfold longitudinalProfile
      exact Continuous.div (by fun_prop) (by fun_prop)
        (fun x => by have := cosh_pos (2*x); positivity)
    exact h.aestronglyMeasurable
  exact ae_of_all _ fun l => by unfold longitudinalProfile;have := cosh_pos (2*l);positivity

theorem longitudinalProfile_margin :
    3 * (1-(49/100:ℝ)^2) * (∫ l, longitudinalProfile l) < 4657/1000 := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (integral_mono longitudinalProfile_integrable major_integrable major_le) (by norm_num)) ?_
  rw [major_integral]
  exact bridge_trial_constant_margin.1


def bridgeLimitProfile (u : EuclideanSpace ℝ (Fin 2)) (l : ℝ) :=
  2/π * exp (-2 * ‖u‖ ^ 2) * (1-(49/100)^2) * longitudinalProfile l

lemma transverse_gaussian :
    (∫ u : EuclideanSpace ℝ (Fin 2), exp (-2 * ‖u‖ ^ 2)) = π/2 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0:ℝ)<2)]
  norm_num

theorem bridgeLimitProfile_margin :
    3 * (∫ u, ∫ l, bridgeLimitProfile u l) < 4657/1000 := by
  unfold bridgeLimitProfile
  simp_rw [integral_const_mul,integral_mul_const,integral_const_mul,transverse_gaussian]
  rw [show 2 / π * (π / 2) = 1 by field_simp,one_mul,← mul_assoc]
  exact longitudinalProfile_margin

end MolecularGround.Fractional.Trimer
