module

public import MolecularGround.Fractional.TrimerAtomicProfile
public import MolecularGround.Analysis.Products

/-! The hydrogen equation error of the smooth atomic profile. -/

open MeasureTheory Filter Real
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicProfile

variable {R μ r : ℝ}

lemma softened_inverse (hR : 0 < R) (hr : 0 < r) :
    1/r - (√(r^2+(R⁻¹^4)^3))⁻¹ ≤ R⁻¹^2 * r ^ (-(4:ℝ)/3) := by
  let t := √(r^2+(R⁻¹^4)^3)
  have ht : 0 < t := by unfold t; positivity
  have hs : t^2 = r^2+(R⁻¹^4)^3 := sq_sqrt (by positivity)
  have h₁ : r ≤ t := by nlinarith [show 0 ≤ (R⁻¹^4)^3 by positivity]
  have h₂ : t-r ≤ R⁻¹^6 := by
    nlinarith [show 0 < R⁻¹^6 by positivity, mul_nonneg hr.le (show 0 ≤ R⁻¹^6 by positivity)]
  have hu : (t-r)^3 * r ≤ R⁻¹^6 * t^3 := by
    calc
      _ = (t-r) * (t-r)^2 * r := by ring
      _ ≤ R⁻¹^6 * t^2 * t := by gcongr; linarith
      _ = _ := by ring
  change 1/r - t⁻¹ ≤ _
  rw [show 1/r - t⁻¹ = (t-r)/(t*r) by field_simp]
  apply (pow_le_pow_iff_left₀ (div_nonneg (sub_nonneg.mpr h₁) (by positivity))
    (by positivity) (by norm_num : (3:ℕ) ≠ 0)).mp
  rw [div_pow,mul_pow,mul_pow,← rpow_mul_natCast hr.le,
    show -(4:ℝ)/3 * ↑(3:ℕ) = -↑(4:ℕ) by norm_num,rpow_neg hr.le,rpow_natCast]
  field_simp at hu ⊢
  exact hu

def defect (u : R3 → ℝ) (x : R3) := -(Δ u x) + (1 - 2/‖x‖) * u x

lemma profile_laplacian (hμ : 0 < μ) (x : R3) :
    Δ (profile μ) x = ((∑ i, radialField 0 (μ^3) i x ^ 2) -
      ∑ i, partialDeriv i (radialField 0 (μ^3) i) x) * profile μ x := by
  rw [laplacian_eq_sum_partialDeriv (profile_smooth hμ),← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf := (radial_smooth 0 (show 0 < μ^3 by positivity) i).1
  have hh : partialDeriv i (profile μ) =
      fun y => -radialField 0 (μ^3) i y * profile μ y := funext (profile_deriv hμ i)
  rw [hh,partialDeriv_mul (hf.neg.differentiable (by simp) x)
    ((profile_smooth hμ).differentiable (by simp) x),profile_deriv hμ]
  simp [partialDeriv]
  ring

lemma profile_defect (hR : 1 ≤ R) {x : R3} (hx : x ≠ 0) :
    |defect (profile (R⁻¹^4)) x| ≤
      R⁻¹^2 * (1 + 2 * ‖x‖ ^ (-(4:ℝ)/3)) * exp (-‖x‖) := by
  have hr : 0 < R := by linarith
  let m := R⁻¹^4
  have hm : 0 < m := by unfold m; positivity
  have ht := radial_sum_error hm x hx
  have hl := radial_div 0 (show 0 < m^3 by positivity) x
  simp only [radialInv,sub_zero] at hl
  have hz := radial_sq_le 0 (show 0 < m^3 by positivity) x
  have hu := softened_inverse hr (norm_pos_iff.mpr hx)
  change 1/‖x‖ - (√(‖x‖^2+m^3))⁻¹ ≤ _ at hu
  have hs : m ≤ R⁻¹^2 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hR)
    (by norm_num)
  have he := (approx hR (χ := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ => rfl) x).2.1
  rw [one_mul] at he
  unfold defect
  rw [profile_laplacian hm,← neg_mul,← add_mul,abs_mul,abs_of_pos (show 0 < profile m x from exp_pos _)]
  refine mul_le_mul ?_ he (exp_pos _).le (by positivity)
  rw [abs_le]
  constructor
  · simp only [div_eq_mul_inv] at hu ⊢
    linarith [sq_nonneg R⁻¹]
  · linarith [show 0 ≤ R⁻¹^2 * ‖x‖ ^ (-(4:ℝ)/3) by positivity]

variable {B L : ℝ} (b : Cutoff B)

def Cutoff.scaled (b : Cutoff B) (R : ℝ) (x : R3) := b.β (R⁻¹ • x)

lemma Cutoff.scaled_smooth (R : ℝ) : ContDiff ℝ ∞ (b.scaled R) :=
  b.test.smooth.comp (by fun_prop)

lemma Cutoff.scaled_lap (x : R3) :
    Δ (b.scaled R) x = R⁻¹^2 * Δ b.β (R⁻¹ • x) := by
  rw [laplacian_eq_sum_partialDeriv (b.scaled_smooth R),laplacian_eq_sum_partialDeriv b.test.smooth,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : partialDeriv i (b.scaled R) = fun y => R⁻¹ • partialDeriv i b.β (R⁻¹ • y) :=
    funext (partialDeriv_comp_smul _ _ _)
  have hs : ContDiff ℝ ∞ (fun y => partialDeriv i b.β (R⁻¹ • y)) :=
    (contDiff_partialDeriv b.test.smooth i).comp (by fun_prop)
  rw [hh,partialDeriv_smul (differentiableAt_const _) (hs.differentiable (by simp) x),
    partialDeriv_comp_smul]
  simp [partialDeriv]
  ring

lemma Cutoff.cross_bound (hR : 1 ≤ R) (hB : 0 ≤ B) (x : R3) :
    |2 * ∑ i, partialDeriv i (b.scaled R) x * partialDeriv i (profile (R⁻¹^4)) x| ≤
      R⁻¹^2 * (B + 64) * exp (-(‖x‖/2)) := by
  have hr : 0 < R := by linarith
  by_cases hx : ‖x‖ < R/2
  · have he : b.scaled R =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx] with y hy
      apply b.one
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hr]
      linarith
    have hz (i) : partialDeriv i (b.scaled R) x = 0 := by simp [partialDeriv,he.fderiv_eq]
    simp only [hz,zero_mul,Finset.sum_const_zero,mul_zero,abs_zero];positivity
  let m := R⁻¹^4
  have hm : 0 < m := by dsimp [m];positivity
  have hg : ∑ i, partialDeriv i (b.scaled R) x ^ 2 ≤ R⁻¹ ^ 2 * B := by
    unfold Cutoff.scaled
    simp only [partialDeriv_comp_smul,smul_eq_mul,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (b.gradient _) (sq_nonneg _)
  have hh : |2 * ∑ i, partialDeriv i (b.scaled R) x * -radialField 0 (m^3) i x| ≤
      R⁻¹^2 * B + 1 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (add_le_add hg (radial_sq_le 0 (show 0 < m^3 by positivity) x))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    generalize partialDeriv i (b.scaled R) x = a
    generalize radialField 0 (m^3) i x = c
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a-c),sq_nonneg (a+c)]
  have he := (approx hR (χ := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ => rfl) x).2.1
  rw [one_mul] at he
  change |2 * ∑ i, partialDeriv i (b.scaled R) x * partialDeriv i (profile m) x| ≤ _
  simp_rw [profile_deriv hm,← mul_assoc,← Finset.sum_mul]
  rw [← mul_assoc]
  rw [abs_mul,abs_of_pos (show 0 < profile m x from exp_pos _)]
  refine (mul_le_mul hh he (exp_pos _).le (by positivity)).trans ?_
  have hk : R^2 ≤ 64 * exp (‖x‖/2) := by
    rw [show exp (‖x‖/2) = exp (‖x‖/4)^2 by rw [sq,← exp_add];congr 1;ring]
    nlinarith [add_one_le_exp (‖x‖/4)]
  have ht : exp (-‖x‖) ≤ R⁻¹^2 * 64 * exp (-(‖x‖/2)) := by
    rw [inv_pow]
    have ht' := mul_le_mul_of_nonneg_right hk (exp_pos (-‖x‖)).le
    rw [mul_assoc 64,← exp_add,show ‖x‖/2 + -‖x‖ = -(‖x‖/2) by ring] at ht'
    field_simp
    linarith
  have hl := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -‖x‖ ≤ -(‖x‖/2) by linarith [norm_nonneg x])) (show 0 ≤ R⁻¹^2*B by positivity)
  linarith

lemma Cutoff.defect_bound (hR : 1 ≤ R) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hl : ∀ y, |Δ b.β y| ≤ L) {x : R3} (hx : x ≠ 0) :
    |defect (fun y => b.scaled R y * profile (R⁻¹^4) y) x| ≤
      R⁻¹^2 * (B+L+65 + 2 * ‖x‖ ^ (-(4:ℝ)/3)) * exp (-(‖x‖/2)) := by
  have hp : 0 < R := by linarith
  let u := profile (R⁻¹^4)
  have hu : ContDiff ℝ ∞ u := profile_smooth (by positivity)
  have he := (approx hR (χ := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ => rfl) x).2.1
  rw [one_mul] at he
  have he' := exp_le_exp.mpr (show -‖x‖ ≤ -(‖x‖/2) by linarith [norm_nonneg x])
  have he'' : |u x| ≤ exp (-(‖x‖/2)) := by
    rw [abs_of_pos (show 0 < u x from exp_pos _)]
    exact he.trans he'
  have h₁ : |b.scaled R x * defect u x| ≤
      R⁻¹^2 * (1 + 2 * ‖x‖ ^ (-(4:ℝ)/3)) * exp (-(‖x‖/2)) := by
    rw [abs_mul,Cutoff.scaled,abs_of_nonneg (b.bounds _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (b.bounds _).2).trans
      ((profile_defect hR hx).trans (mul_le_mul_of_nonneg_left he' (by positivity)))
  have h₂ : |Δ (b.scaled R) x * u x| ≤ R⁻¹^2 * L * exp (-(‖x‖/2)) := by
    rw [b.scaled_lap,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hl _) (sq_nonneg _)) he''
      (abs_nonneg _) (by positivity)
  have h₃ := b.cross_bound hR hB x
  have hh := laplacian_smul_eq (b.scaled_smooth R) hu x
  simp only [smul_eq_mul] at hh
  change |defect (fun y => b.scaled R y * u y) x| ≤ _
  unfold defect at *
  rw [hh,abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

def majorant (A : ℝ) (x : R3) :=
  2*A^2 * exp (-‖x‖) + 8 * (‖x‖ ^ (-(8:ℝ)/3) * exp (-‖x‖))

lemma majorant_integrable (A : ℝ) : Integrable (majorant A) := by
  have h := integral_rpow_norm_mul_exp (s := -(8:ℝ)/3) (by norm_num) (κ := 1) (by norm_num)
  have he := hydrogen_mass (k := 1) (by norm_num)
  simp only [one_mul] at h he
  exact (he.1.const_mul _).add (h.1.const_mul _)

lemma Cutoff.majorizes (hR : 1 ≤ R) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hl : ∀ y, |Δ b.β y| ≤ L) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {x : R3} (hx : x ≠ 0) :
    (defect (fun y => a * (b.scaled R y * profile (R⁻¹^4) y)) x)^2 ≤
      R⁻¹^4 * majorant (B+L+65) x := by
  let f := fun y => b.scaled R y * profile (R⁻¹^4) y
  have hf : ContDiff ℝ ∞ f := (b.scaled_smooth R).mul (profile_smooth (by
    have : 0 < R := by linarith
    positivity))
  have hh : defect (fun y => a * f y) x = a * defect f x := by
    have hm := laplacian_smul_eq (contDiff_const (c := a)) hf x
    simp [smul_eq_mul,partialDeriv] at hm
    unfold defect
    rw [hm]
    ring
  rw [hh,← sq_abs,abs_mul,abs_of_nonneg ha]
  refine (pow_le_pow_left₀ (mul_nonneg ha (abs_nonneg _))
    ((mul_le_of_le_one_left (abs_nonneg _) ha').trans (b.defect_bound hR hB hL hl hx)) 2).trans ?_
  have he : exp (-(‖x‖/2)) ^ 2 = exp (-‖x‖) := by rw [sq,← exp_add];congr 1;ring
  have hp : ‖x‖ ^ (-(8:ℝ)/3) = (‖x‖ ^ (-(4:ℝ)/3))^2 := by
    rw [← rpow_mul_natCast (norm_nonneg _)];norm_num
  rw [mul_pow,he,mul_pow,← pow_mul,majorant,hp]
  have hk (c d : ℝ) : (c+2*d)^2 ≤ 2*c^2+8*d^2 := by nlinarith [sq_nonneg (c-2*d)]
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hk (B+L+65) (‖x‖ ^ (-(4:ℝ)/3))) (exp_pos (-‖x‖)).le) (show 0 ≤ R⁻¹^4 by positivity)
    using 1 <;> ring

def Accurate {K : ℝ} (T : AtomicTrial (R/8) K) (A : ℝ) : Prop :=
  (∀ x y, ‖x‖ = ‖y‖ → T.u x = T.u y) ∧
  (∀ x, 0 ≤ T.u x ∧ T.u x ≤ exp (-‖x‖)) ∧
  (∀ x, |T.u x - exp (-‖x‖)/√π| ≤ 66560/R^2) ∧
  Integrable (fun x => defect T.u x ^ 2) ∧ (∫ x, defect T.u x ^ 2) ≤ A/R^4

theorem eventually_accurate :
    ∃ K A : ℝ, 0 < K ∧ 0 ≤ A ∧ ∀ᶠ D : ℝ in atTop, ∃ T : AtomicTrial (D/8) K, Accurate T A := by
  obtain ⟨B,hB,⟨b⟩⟩ := exists_cutoff
  obtain ⟨L,hL⟩ := b.test.laplacian.compact.exists_bound_of_continuous b.test.laplacian.smooth.continuous
  have hl : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let M := majorant (B+L+65)
  have hi : Integrable M := majorant_integrable _
  have hm : 0 ≤ ∫ x, M x := integral_nonneg fun x => by dsimp [M,majorant]; positivity
  refine ⟨4*B+1/2,4096*(∫ x, M x),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 256] with D hd
  have hr : 32 ≤ D/8 := by linarith
  obtain ⟨T,hrad,hu,he,a,ha,ha',hf⟩ := b.trial hB hr
  refine ⟨T,hrad,hu,fun x => (he x).trans_eq (by ring),?_⟩
  have hb : ∀ᵐ x, defect T.u x ^ 2 ≤ (D/8)⁻¹^4 * M x := by
    have hn : ∀ᵐ x : R3, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    rw [funext hf]
    exact b.majorizes (by linarith) hB hl hL ha ha' hx
  have hme : AEStronglyMeasurable (fun x => defect T.u x ^ 2) volume := by
    have hs := T.test.laplacian.smooth.continuous
    have ht := T.test.smooth.continuous
    exact Measurable.aestronglyMeasurable (by unfold defect;fun_prop)
  have ht := (hi.const_mul ((D/8)⁻¹^4)).mono_nonneg hme (ae_of_all _ fun x => sq_nonneg _) hb
  refine ⟨ht,(integral_mono_ae ht (hi.const_mul _) hb).trans_eq ?_⟩
  rw [integral_const_mul]
  ring

end MolecularGround.Fractional.Trimer.AtomicProfile
