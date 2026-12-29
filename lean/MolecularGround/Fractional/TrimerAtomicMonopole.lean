module

public import MolecularGround.Fractional.TrimerAtomicProfile

/-! Uniform uncut Coulomb residual for a localized spectator. -/

open MeasureTheory Filter Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicProfile

def kernel (x : R3) := ‖x‖ ^ (-(2:ℝ)) * exp (-‖x‖)

lemma kernel_integrable : Integrable kernel := by
  unfold kernel
  simpa only [one_mul] using (integral_rpow_norm_mul_exp (s := -2) (by norm_num)
    (κ := 1) (by norm_num)).1

def envelope (x z y : R3) :=
  648 * exp (-‖y-z‖) + (512 * exp 1) * kernel (y-x)

def errorMass := 648 * (8*π) + 512 * exp 1 * ∫ w, kernel w

lemma envelope_integral (x z : R3) :
    Integrable (envelope x z) ∧ (∫ y, envelope x z y) = errorMass := by
  have he := hydrogen_mass (k := 1) (by norm_num)
  norm_num at he
  have hi : Integrable (fun y : R3 => exp (-‖y-z‖)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right volume (-z)).integrable_comp_of_integrable he.1
  have hi' : Integrable (fun y : R3 => kernel (y-x)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right volume (-x)).integrable_comp_of_integrable kernel_integrable
  refine ⟨(hi.const_mul _).add (hi'.const_mul _),?_⟩
  unfold envelope
  rw [integral_add (hi.const_mul _) (hi'.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub_right_eq_self (fun y => exp (-‖y‖)) z,integral_sub_right_eq_self kernel x,he.2]
  rfl

lemma radial_moments {s : ℝ} (hs : 0 ≤ s) :
    s * exp (-s) ≤ 2 * exp (-(s/2)) ∧ s^2 * exp (-s) ≤ 16 * exp (-(s/2)) := by
  have he : s ≤ 2 * exp (s/2) := by linarith [add_one_le_exp (s/2)]
  have he' : s^2 ≤ 16 * exp (s/2) := by
    have hh : exp (s/2) = exp (s/4)^2 := by rw [sq,← exp_add];congr 1;ring
    rw [hh]
    nlinarith [add_one_le_exp (s/4)]
  have hh : exp (-(s/2)) = exp (s/2) * exp (-s) := by rw [← exp_add];congr 1;ring
  rw [hh,← mul_assoc,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right he (exp_pos _).le,
    mul_le_mul_of_nonneg_right he' (exp_pos _).le⟩

lemma residual_scalar {s d r u : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hr : 0 < r)
    (h₁ : |r-d| ≤ s) (h₂ : r ≤ d+s) (hu : 0 ≤ u) (he : u ≤ exp (-s)) :
    (r^2 * (1/d - 1/r) * u)^2 ≤
      648 * exp (-s) + (512 * exp 1) * (d ^ (-(2:ℝ)) * exp (-d)) := by
  have h : |r^2 * (1/d - 1/r) * u| ≤ 18 * exp (-(s/2)) + 16/d * exp (1/2) * exp (-(d/2)) := by
    rw [show r^2 * (1/d - 1/r) * u = r/d * (r-d) * u by field_simp,
      abs_mul,abs_mul,abs_of_pos (div_pos hr hd),abs_of_nonneg hu]
    refine (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right h₂ hd.le) h₁
      (abs_nonneg _) (by positivity)) he hu (by positivity)).trans ?_
    rw [show (d+s)/d * s * exp (-s) = s*exp (-s) + (s^2*exp (-s))/d by field_simp]
    obtain ⟨ha,hb⟩ := radial_moments hs
    by_cases hh : 1 ≤ d
    · have ht := div_le_self (show 0 ≤ s^2*exp (-s) by positivity) hh
      linarith [show 0 ≤ 16/d * exp (1/2) * exp (-(d/2)) by positivity]
    have hk : exp (-(s/2)) ≤ exp (1/2) * exp (-(d/2)) := by
      rw [← exp_add];exact exp_le_exp.mpr (by linarith)
    have ht := div_le_div_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hk
      (by norm_num))) hd.le
    rw [show 16/d * exp (1/2) * exp (-(d/2)) = 16*(exp (1/2)*exp (-(d/2)))/d by ring]
    linarith [exp_pos (-(s/2))]
  refine (sq_le_sq.mpr (h.trans (le_abs_self _))).trans ?_
  have aux (a b : ℝ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]
  have hex (t : ℝ) : exp (-(t/2))^2 = exp (-t) := by rw [sq,← exp_add];congr 1;ring
  have hex' : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add];norm_num
  refine (aux _ _).trans_eq ?_
  simp only [mul_pow,div_pow,hex,hex',rpow_neg hd.le,rpow_two]
  ring

variable {R K : ℝ} (T : AtomicTrial R K)

def repulsionError (x z y : R3) :=
  ((1/dist x y - 1/dist x z) * T.translate z y)^2

theorem repulsionError_bound (hu : ∀ y, 0 ≤ T.u y ∧ T.u y ≤ exp (-‖y‖))
    (x z : R3) (hr : 0 < dist x z) :
    Integrable (repulsionError T x z) ∧
      (∫ y, repulsionError T x z y) ≤ errorMass / dist x z ^ 4 := by
  obtain ⟨hi,he⟩ := envelope_integral x z
  have h : ∀ᵐ y, repulsionError T x z y ≤ envelope x z y / dist x z^4 := by
    have hh : ∀ᵐ y : R3, y ≠ x := by simp [ae_iff]
    filter_upwards [hh] with y hy
    obtain ⟨hu₀,hu'⟩ := hu (y-z)
    have hl := residual_scalar (s := ‖y-z‖) (norm_nonneg _)
      (dist_pos.mpr hy.symm) hr (by
        rw [← dist_eq_norm,dist_comm y z,dist_comm x z,dist_comm x y]; exact abs_dist_sub_le z y x)
      (by rw [← dist_eq_norm];exact dist_triangle x y z) hu₀ hu'
    rw [le_div_iff₀ (by positivity)]
    unfold repulsionError AtomicTrial.translate envelope kernel
    rw [← dist_eq_norm y x,dist_comm y x]
    convert hl using 1
    ring
  have hm : AEStronglyMeasurable (repulsionError T x z) volume := by
    have hh := (T.translated_test z).smooth.continuous
    unfold repulsionError
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hh := (hi.div_const (dist x z^4)).mono_nonneg hm
    (ae_of_all _ fun y => sq_nonneg _) h
  refine ⟨hh,(integral_mono_ae hh (hi.div_const _) h).trans_eq ?_⟩
  rw [integral_div,he]

end MolecularGround.Fractional.Trimer.AtomicProfile
