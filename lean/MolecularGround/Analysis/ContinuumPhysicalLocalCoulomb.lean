module

public import MolecularGround.Analysis.ContinuumComplexCartesian

open Complex Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- Joint local Coulomb branch at any separated real center; no exterior
large-radius margin is imposed. The existing reciprocal square-root branch
and complex Cartesian dot estimate are reused. -/
def continuumLocalCoulombArgument (R z₀ : R3) (z : ContinuumComplexR3) : ℂ :=
  (continuumComplexDot (z-continuumRealEmbed R) (z-continuumRealEmbed R)-(‖z₀-R‖^2:ℝ))/((‖z₀-R‖^2:ℝ):ℂ)

def continuumLocalCoulombInverse (R z₀ : R3) (z : ContinuumComplexR3) : ℂ :=
  (‖z₀-R‖:ℂ)⁻¹*continuumReciprocalSqrt (continuumLocalCoulombArgument R z₀ z)

theorem continuumLocalCoulombArgument_bound (R z₀ : R3) (hz₀ : z₀≠R) (z : ContinuumComplexR3)
    (hz : ‖z-continuumRealEmbed z₀‖≤‖z₀-R‖/16) :
    ‖continuumLocalCoulombArgument R z₀ z‖≤3/4 := by
  let d := ‖z₀-R‖
  let y := continuumRealEmbed (z₀-R)
  let w := z-continuumRealEmbed R
  have hd : 0<d := norm_pos_iff.2 (sub_ne_zero.2 hz₀)
  have hy : ‖y‖=d := continuumRealEmbed_norm _
  have he : w-y=z-continuumRealEmbed z₀ := by
    ext i
    simp [w,y,continuumRealEmbed,PiLp.sub_apply]
  have hwy : ‖w-y‖≤d/16 := by rw [he];exact hz
  have hw : ‖w‖≤17*d/16 := by
    have h := norm_add_le (w-y) y
    rw [sub_add_cancel,hy] at h
    linarith
  have hquad : continuumComplexDot w w-(d^2:ℝ)=continuumComplexDot (w-y) w+continuumComplexDot y (w-y) := by
    rw [←continuumComplexDot_real_self (z₀-R)]
    unfold continuumComplexDot
    simp only [PiLp.sub_apply,sub_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  unfold continuumLocalCoulombArgument
  change ‖(continuumComplexDot w w-(d^2:ℝ))/((d^2:ℝ):ℂ)‖≤_
  rw [hquad,norm_div,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg d)]
  apply (div_le_iff₀ (sq_pos_of_pos hd)).2
  have h := norm_add_le (continuumComplexDot (w-y) w) (continuumComplexDot y (w-y))
  have h1 := continuumComplexDot_bound (w-y) w
  have h2 := continuumComplexDot_bound y (w-y)
  have ha := mul_le_mul hwy hw (norm_nonneg _) (by positivity)
  have hb := mul_le_mul_of_nonneg_left hwy (norm_nonneg y)
  rw [hy] at h2 hb
  nlinarith only [h,h1,h2,ha,hb,sq_nonneg d]

theorem continuumLocalCoulombInverse_analyticAt (R z₀ : R3) (hz₀ : z₀≠R) (z : ContinuumComplexR3)
    (hz : ‖z-continuumRealEmbed z₀‖≤‖z₀-R‖/16) :
    AnalyticAt ℂ (continuumLocalCoulombInverse R z₀) z := by
  have ha := continuumLocalCoulombArgument_bound R z₀ hz₀ z hz
  have hp : 0<(1+continuumLocalCoulombArgument R z₀ z).re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans ha)).1
    rw [Complex.add_re,Complex.one_re]
    linarith
  have hslit : 1+continuumLocalCoulombArgument R z₀ z∈Complex.slitPlane := Or.inl hp
  have harg : AnalyticAt ℂ (continuumLocalCoulombArgument R z₀) z := by
    unfold continuumLocalCoulombArgument
    have hc' : AnalyticAt ℂ (fun w : ContinuumComplexR3 => continuumComplexDot (w-continuumRealEmbed R) (w-continuumRealEmbed R)) z := by
      unfold continuumComplexDot
      have hp (i : Fin 3) : AnalyticAt ℂ (fun w : ContinuumComplexR3 => (w-continuumRealEmbed R) i) z := by
        simp only [PiLp.sub_apply]
        exact ((EuclideanSpace.proj (𝕜:=ℂ) i).analyticAt z).fun_sub analyticAt_const
      generalize (Finset.univ : Finset (Fin 3)) = s
      induction s using Finset.induction_on with
      | empty => simp; exact analyticAt_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hp i).fun_mul (hp i)).fun_add ih
    exact (hc'.fun_sub analyticAt_const).div_const
  unfold continuumLocalCoulombInverse continuumReciprocalSqrt
  fun_prop (disch := exact hslit)

theorem continuumLocalCoulombInverse_bound (R z₀ : R3) (hz₀ : z₀≠R) (z : ContinuumComplexR3)
    (hz : ‖z-continuumRealEmbed z₀‖≤‖z₀-R‖/16) :
    ‖continuumLocalCoulombInverse R z₀ z‖≤3/‖z₀-R‖ := by
  have hd : 0<‖z₀-R‖ := norm_pos_iff.2 (sub_ne_zero.2 hz₀)
  have h := continuumReciprocalSqrt_bound (continuumLocalCoulombArgument_bound R z₀ hz₀ z hz)
  have h' := norm_sub_le (continuumReciprocalSqrt (continuumLocalCoulombArgument R z₀ z)-1) (-1:ℂ)
  simp only [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_one] at h'
  have hB : ‖continuumReciprocalSqrt (continuumLocalCoulombArgument R z₀ z)‖≤3 := by
    linarith [continuumLocalCoulombArgument_bound R z₀ hz₀ z hz]
  unfold continuumLocalCoulombInverse
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hd.le,div_eq_mul_inv,mul_comm 3]
  exact mul_le_mul_of_nonneg_left hB (inv_nonneg.2 hd.le)

theorem continuumLocalCoulombInverse_real (R z₀ x : R3) (hz₀ : z₀≠R) (hx : x≠R) :
    continuumLocalCoulombInverse R z₀ (continuumRealEmbed x)=((‖x-R‖⁻¹:ℝ):ℂ) := by
  let d := ‖z₀-R‖
  let r := ‖x-R‖
  have hd : 0<d := norm_pos_iff.2 (sub_ne_zero.2 hz₀)
  have hr : 0<r := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have he : continuumRealEmbed x-continuumRealEmbed R=continuumRealEmbed (x-R) := by
    ext i
    simp [continuumRealEmbed,PiLp.sub_apply]
  have harg : continuumLocalCoulombArgument R z₀ (continuumRealEmbed x)=((r^2/d^2-1:ℝ):ℂ) := by
    unfold continuumLocalCoulombArgument
    rw [he,continuumComplexDot_real_self]
    change (((r^2:ℝ):ℂ)-((d^2:ℝ):ℂ))/((d^2:ℝ):ℂ)=((r^2/d^2-1:ℝ):ℂ)
    push_cast
    have hd0 : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
    field_simp [hd0]
  unfold continuumLocalCoulombInverse
  rw [harg,continuumReciprocalSqrt_real (by have h : 0<r^2/d^2 := div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hd);linarith)]
  have hs : Real.sqrt (1+(r^2/d^2-1))=r/d := by
    rw [show 1+(r^2/d^2-1)=(r/d)^2 by ring,Real.sqrt_sq (div_nonneg hr.le hd.le)]
  rw [hs]
  change (d:ℂ)⁻¹*(↑((r/d)⁻¹):ℂ)=(↑(r⁻¹):ℂ)
  push_cast
  have hd0 : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hr0 : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  field_simp [hd0,hr0]

end MolecularGround
