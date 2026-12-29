module

public import MolecularGround.Fractional.TrimerLowSectorUpper
public import MolecularGround.Analysis.LaplaceIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Quantitative normalization and uniform errors of compact radial hydrogen trials. -/

open MeasureTheory Filter Real
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

namespace AtomicProfile

lemma hydrogen_mass {k : ℝ} (hk : 0 < k) :
    Integrable (fun x : R3 => exp (-(k*‖x‖))) volume ∧
    (∫ x : R3, exp (-(k*‖x‖))) = 8*π/k^3 := by
  have hh := integral_rpow_norm_mul_exp (s := 0) (by norm_num) hk
  have hg : Gamma 3 = 2 := by
    norm_num [show (3:ℝ) = ↑(2:ℕ) + 1 by norm_num,Gamma_nat_eq_factorial]
  have hV : volume.real (Metric.ball (0 : R3) 1) = π * 4/3 := by
    rw [measureReal_def,EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
    ring
  simp only [rpow_zero,one_mul,zero_add,hV,hg,Real.rpow_neg hk.le] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  norm_num
  ring

variable {R : ℝ} {χ : R3 → ℝ}

lemma approx (hR : 1 ≤ R) (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (ho : ∀ x, ‖x‖ ≤ R/2 → χ x = 1) (x : R3) :
    0 ≤ χ x * profile (R⁻¹^4) x ∧ χ x * profile (R⁻¹^4) x ≤ exp (-‖x‖) ∧
    exp (-‖x‖) - χ x * profile (R⁻¹^4) x ≤ 16/R^2 := by
  have hp : 0 < R := by linarith
  have h₀ : 0 ≤ R⁻¹ := by positivity
  let t := √(‖x‖^2 + (R⁻¹^4)^3)
  have ht : 0 ≤ t := sqrt_nonneg _
  have hs : t^2 = ‖x‖^2 + (R⁻¹^4)^3 := sq_sqrt (by positivity)
  have hx : ‖x‖ ≤ t := by nlinarith [show 0 ≤ (R⁻¹^4)^3 by positivity]
  have hn := mul_nonneg (hb x).1 (exp_pos (-t)).le
  refine ⟨hn,(mul_le_of_le_one_left (exp_pos (-t)).le (hb x).2).trans
    (exp_le_exp.mpr (neg_le_neg hx)),?_⟩
  by_cases hh : ‖x‖ ≤ R/2
  · rw [ho x hh,one_mul]
    have hj : t - ‖x‖ ≤ R⁻¹^2 := by
      have h : (R⁻¹^4)^3 ≤ (R⁻¹^2)^2 := by
        rw [← pow_mul,← pow_mul]
        exact pow_le_pow_of_le_one h₀ (inv_le_one_of_one_le₀ hR) (by norm_num)
      nlinarith [norm_nonneg x,mul_nonneg (norm_nonneg x) (sq_nonneg R⁻¹)]
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (‖x‖-t)) (exp_pos (-‖x‖)).le
    rw [← exp_add,show ‖x‖-t + -‖x‖ = -t by ring] at he
    change exp (-‖x‖) - exp (-t) ≤ _
    rw [div_eq_mul_inv,← inv_pow]
    nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr hx)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg x))),sq_nonneg R⁻¹]
  · refine (sub_le_self _ hn).trans ?_
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he := add_one_le_exp (‖x‖/2)
    rw [one_mul,show ‖x‖ = ‖x‖/2 + ‖x‖/2 by ring,exp_add]
    nlinarith

lemma mass_bounds (hR : 32 ≤ R) (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (ho : ∀ x, ‖x‖ ≤ R/2 → χ x = 1)
    {u : R3 → ℝ} (ht : IsTest u) (hu : u = fun x => χ x * profile (R⁻¹^4) x) :
    1 ≤ (∫ x, u x ^ 2) ∧ (∫ x, u x ^ 2) ≤ π ∧ π - (∫ x, u x ^ 2) ≤ 1024/R^2 := by
  have hp : 0 < R := by linarith
  have he := hydrogen_mass (k := 1) (by norm_num)
  have he' := hydrogen_mass (k := 2) (by norm_num)
  have h (x : R3) : exp (-(2 * ‖x‖)) = exp (-‖x‖)^2 := by rw [sq,← exp_add];congr 1;ring
  simp only [h] at he'
  norm_num at he he'
  have hi := ht.memLp.integrable_sq
  have hh (x : R3) : 0 ≤ u x ∧ u x ≤ exp (-‖x‖) ∧ exp (-‖x‖) - u x ≤ 16/R^2 :=
    hu.symm ▸ approx (by linarith : 1 ≤ R) hb ho x
  have ha := integral_mono hi he'.1 (fun x => pow_le_pow_left₀ (hh x).1 (hh x).2.1 2)
  have hc : (∫ x : R3, exp (-‖x‖)^2 - u x ^ 2) ≤ ∫ x : R3, (32/R^2) * exp (-‖x‖) := by
    refine integral_mono (he'.1.sub hi) (he.1.const_mul _) fun x => ?_
    change exp (-‖x‖)^2 - u x^2 ≤ _
    have hl := mul_le_mul (hh x).2.2 (show exp (-‖x‖)+u x ≤ 2*exp (-‖x‖) by
      linarith [(hh x).2.1]) (by linarith [(hh x).1,exp_pos (-‖x‖)]) (by positivity)
    simp only [div_eq_mul_inv] at hl ⊢
    linarith
  rw [integral_sub he'.1 hi,integral_const_mul,he.2,he'.2] at hc
  rw [he'.2] at ha
  have hL : 1024/R^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith
  have hm : π - (∫ x, u x ^ 2) ≤ 1024/R^2 := by
    have hh' : 32/R^2 * (8*π) ≤ 1024/R^2 := by
      field_simp
      linarith [pi_lt_four]
    linarith
  exact ⟨by linarith [pi_gt_three],by linarith,hm⟩

lemma normalized_error {m u e : ℝ} (hm : 1 ≤ m) (hm' : m ≤ π)
    (hm'' : π - m ≤ 1024/R^2) (hu : 0 ≤ u) (hu' : u ≤ e)
    (he : e ≤ 1) (ha : e - u ≤ 16/R^2) :
    |(√m)⁻¹ * u - e/√π| ≤ 1040/R^2 ∧ (√m)⁻¹ * u ≤ e := by
  have hp := one_le_sqrt.mpr hm
  have hp' : 1 ≤ √π := one_le_sqrt.mpr (by linarith [pi_gt_three])
  have h : 0 < √m := by linarith
  have h' : 0 < √π := by linarith
  have hle := sqrt_le_sqrt hm'
  have hs : √π - √m ≤ π - m := by
    nlinarith [sq_sqrt pi_pos.le,sq_sqrt (show 0 ≤ m by linarith)]
  have hq : (√m)⁻¹ - (√π)⁻¹ ≤ 1024/R^2 := by
    rw [inv_sub_inv h.ne' h'.ne']
    exact (div_le_self (sub_nonneg.mpr hle) (one_le_mul_of_one_le_of_one_le hp hp')).trans
      (hs.trans hm'')
  have hv := inv_anti₀ h hle
  have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hv) (hu'.trans he)
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr hu') (inv_le_one_of_one_le₀ hp')
  rw [div_eq_inv_mul,abs_le]
  refine ⟨⟨?_,?_⟩,(mul_le_of_le_one_left hu (inv_le_one_of_one_le₀ hp)).trans hu'⟩
  all_goals simp only [div_eq_mul_inv] at ha hq ⊢
  · linarith [mul_nonneg (sub_nonneg.mpr hv) hu,show 0 ≤ (R^2)⁻¹ by positivity]
  · linarith [mul_nonneg (inv_nonneg.mpr h'.le) (sub_nonneg.mpr hu'),show 0 ≤ (R^2)⁻¹ by positivity]

structure Cutoff (B : ℝ) where
  β : R3 → ℝ
  test : IsTest β
  radial : ∀ x y, ‖x‖ = ‖y‖ → β x = β y
  bounds : ∀ x, 0 ≤ β x ∧ β x ≤ 1
  one : ∀ x, ‖x‖ ≤ 1/2 → β x = 1
  zero : ∀ x, 1 ≤ ‖x‖ → β x = 0
  gradient : ∀ x, ∑ i, partialDeriv i β x^2 ≤ B

theorem exists_cutoff : ∃ B : ℝ, 0 ≤ B ∧ Nonempty (Cutoff B) := by
  let β₀ : ContDiffBump (0 : ℝ) := ⟨1/4,1,by norm_num,by norm_num⟩
  let β := fun x : R3 => β₀ (‖x‖^2)
  have hβ : ContDiff ℝ ∞ β := β₀.contDiff.comp (by
    simpa using contDiff_normSq_sub (ℓ := ContinuousLinearMap.id ℝ R3) (c := 0))
  have hzero (x : R3) (hx : 1 ≤ ‖x‖) : β x = 0 := by
    apply β₀.zero_of_le_dist
    rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
    change (1:ℝ) ≤ _
    nlinarith
  have hcomp : HasCompactSupport β := .intro (isCompact_closedBall 0 1) fun x hx =>
    hzero x (by rw [Metric.mem_closedBall,dist_zero_right] at hx; exact le_of_not_ge hx)
  obtain ⟨B,hB⟩ := (HasCompactSupport.intro (f := fun x => ∑ i, partialDeriv i β x^2)
    hcomp.isCompact fun x hx => by simp [partialDeriv_eq_zero_of_notMem_tsupport hx]).exists_bound_of_continuous
    (continuous_finsetSum _ fun i _ => (contDiff_partialDeriv hβ i).continuous.pow 2)
  have hp : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B,hp,⟨⟨β,⟨hβ,hcomp⟩,fun x y h => by simp [β,h],fun x =>
    ⟨β₀.nonneg,β₀.le_one⟩,?_,hzero,fun x => (le_abs_self _).trans (hB x)⟩⟩⟩
  intro x hx
  apply β₀.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
  change _ ≤ (1/4:ℝ)
  nlinarith [norm_nonneg x]

variable {B : ℝ}

theorem Cutoff.trial (b : Cutoff B) (hB : 0 ≤ B) (hR : 32 ≤ R) :
    ∃ T : AtomicTrial R (4*B+1/2),
      (∀ x y, ‖x‖ = ‖y‖ → T.u x = T.u y) ∧
      (∀ x, 0 ≤ T.u x ∧ T.u x ≤ exp (-‖x‖)) ∧
      (∀ x, |T.u x - exp (-‖x‖)/√π| ≤ 1040/R^2) ∧
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∀ x, T.u x = a * (b.β (R⁻¹ • x) * profile (R⁻¹^4) x) := by
  have hp : 0 < R := by linarith
  let χ := fun x : R3 => b.β (R⁻¹ • x)
  have hc (x : R3) (hx : R ≤ ‖x‖) : χ x = 0 := b.zero _ (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hp]
    simpa)
  have ho (x : R3) (hx : ‖x‖ ≤ R/2) : χ x = 1 := b.one _ (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp]
    linarith)
  have ht : IsTest χ := ⟨b.test.smooth.comp (by fun_prop),
    .intro (isCompact_closedBall 0 R) fun x hx => hc x (by
      rw [Metric.mem_closedBall,dist_zero_right] at hx; exact le_of_not_ge hx)⟩
  have hgrad (x) : ∑ i, partialDeriv i χ x ^ 2 ≤ R⁻¹ ^ 2 * B := by
    simp only [χ,partialDeriv_comp_smul,smul_eq_mul,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (b.gradient _) (sq_nonneg _)
  let u (x : R3) := χ x * profile (R⁻¹ ^ 4) x
  have hu : IsTest u :=
    ⟨ht.smooth.mul (profile_smooth (by positivity)),ht.compact.mul_right⟩
  let m := ∫ x, u x ^ 2
  obtain ⟨hm,hm',hm''⟩ := mass_bounds hR (fun x => b.bounds (R⁻¹ • x)) ho hu rfl
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  let a := (√m)⁻¹
  have ha2 : a^2 * m = 1 := by
    rw [show a^2 = m⁻¹ by unfold a; rw [inv_pow,Real.sq_sqrt hm₀.le],inv_mul_cancel₀ hm₀.ne']
  have hs (x : R3) := approx (by linarith : 1 ≤ R) (fun x => b.bounds (R⁻¹ • x)) ho x
  have he (x : R3) := normalized_error hm hm' hm'' (hs x).1 (hs x).2.1
    (exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg x))) (hs x).2.2
  refine ⟨⟨fun x => a * u x, ⟨contDiff_const.mul hu.smooth,hu.compact.mul_left⟩,
    fun x hx => by simp [u,hc x hx], ?_, ?_⟩,?_, fun x => ⟨mul_nonneg (by dsimp [a];positivity)
      (hs x).1,(he x).2⟩,fun x => (he x).1, a,by dsimp [a];positivity,
        inv_le_one_of_one_le₀ (one_le_sqrt.mpr hm),fun _ => rfl⟩
  · simp only [mul_pow,integral_const_mul]
    exact ha2
  · rw [form_const hu]
    have h := trial_energy (μ := R⁻¹ ^ 4) (f := u) (by positivity) ht (by positivity)
      hgrad ho hc rfl
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans ?_
    rw [mul_left_comm,ha2,mul_one]
    have hpow : R⁻¹^4 ≤ R⁻¹^2 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    rw [div_eq_mul_inv (4*B+1/2),← inv_pow]
    linarith
  · intro x y hxy
    have hh := b.radial (R⁻¹ • x) (R⁻¹ • y) (by simp [norm_smul,hxy])
    simp [u,χ,profile,hxy,hh]

theorem eventually_atomic_profile :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ D : ℝ in atTop, ∃ T : AtomicTrial (D/8) K,
      (∀ x y, ‖x‖ = ‖y‖ → T.u x = T.u y) ∧
      (∀ x, 0 ≤ T.u x ∧ T.u x ≤ exp (-‖x‖)) ∧
      (∀ x, |T.u x - exp (-‖x‖)/√π| ≤ 66560/D^2) := by
  obtain ⟨B,hB,⟨b⟩⟩ := exists_cutoff
  refine ⟨4*B+1/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 256] with D hd
  obtain ⟨T,hr,hu,he,_⟩ := b.trial hB (show 32 ≤ D/8 by linarith)
  refine ⟨T,hr,hu,fun x => (he x).trans_eq ?_⟩
  ring

end AtomicProfile

end MolecularGround.Fractional.Trimer
