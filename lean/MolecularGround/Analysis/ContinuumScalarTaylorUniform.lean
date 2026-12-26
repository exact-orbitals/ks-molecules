module

public import Mathlib.Analysis.Complex.CauchyIntegral

open Complex Set Metric
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Cauchy's formula gives a uniform bound of the second-order Taylor remainder from a bound on a
circle around the points. -/
theorem continuumScalarTaylorUniform (f : ℂ→ℂ) (c w : ℂ) (R M : ℝ)
    (hR : 0<R) (hM : 0≤M) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hB : ∀ y∈sphere c R,‖f y‖≤M) (hw : ‖w-c‖≤R/2) :
    ‖f w-f c-(w-c)*deriv f c‖≤(2*M/R^2)*‖w-c‖^2 := by
  let K : ℂ→ℂ := fun y => (y-w)⁻¹*f y
  let L : ℂ→ℂ := fun y => (y-c)⁻¹*f y
  let D : ℂ→ℂ := fun y => (1/(y-c)^2)*f y
  let F : ℂ→ℂ := fun y => K y-L y-(w-c)*D y
  have hSphere (y : ℂ) (hy : y∈sphere c R) : ‖y-c‖=R := by simpa [mem_sphere,dist_eq_norm] using hy
  have hDist (y : ℂ) (hy : y∈sphere c R) : R/2≤‖y-w‖ := by
    have h := norm_add_le (y-w) (w-c)
    have he : y-w+(w-c)=y-c := by ring
    rw [he,hSphere y hy] at h
    linarith
  have hyc (y : ℂ) (hy : y∈sphere c R) : y-c≠0 := norm_ne_zero_iff.1 (by rw [hSphere y hy];exact hR.ne')
  have hyw (y : ℂ) (hy : y∈sphere c R) : y-w≠0 := norm_ne_zero_iff.1 (by linarith [hDist y hy])
  have hCont := hf.continuousOn.mono (sphere_subset_closedBall (x:=c) (ε:=R))
  have hK : CircleIntegrable K c R := ((continuous_id.sub continuous_const).continuousOn.inv₀ hyw |>.mul hCont).circleIntegrable hR.le
  have hL : CircleIntegrable L c R := ((continuous_id.sub continuous_const).continuousOn.inv₀ hyc |>.mul hCont).circleIntegrable hR.le
  have hD : CircleIntegrable D c R := ((continuousOn_const.div ((continuous_id.sub continuous_const).continuousOn.pow 2)
    (fun y hy => pow_ne_zero _ (hyc y hy))).mul hCont).circleIntegrable hR.le
  have hw' : w∈ball c R := by rw [mem_ball,dist_eq_norm];linarith
  have hc' : c∈ball c R := mem_ball_self hR
  have hKformula := hf.circleIntegral_sub_inv_smul hw'
  have hLformula := hf.circleIntegral_sub_inv_smul hc'
  have hDformula := hf.deriv_eq_smul_circleIntegral hR
  change (∮ y in C(c,R),K y)=(2*Real.pi*Complex.I)*f w at hKformula
  change (∮ y in C(c,R),L y)=(2*Real.pi*Complex.I)*f c at hLformula
  change (∮ y in C(c,R),D y)=(2*Real.pi*Complex.I)*deriv f c at hDformula
  have hDc : CircleIntegrable (fun y=>(w-c)*D y) c R := by
    unfold CircleIntegrable
    exact hD.const_mul (w-c)
  have hEq : (2*Real.pi*Complex.I:ℂ)⁻¹ • (∮ y in C(c,R),F y)=f w-f c-(w-c)*deriv f c := by
    change (2*Real.pi*Complex.I:ℂ)⁻¹ • (∮ y in C(c,R), (K-L) y-(w-c)*D y)=_
    have hKL := circleIntegral.integral_sub hK hL
    change (∮ y in C(c,R), (K-L) y)=(∮ y in C(c,R), K y)-(∮ y in C(c,R),L y) at hKL
    rw [circleIntegral.integral_sub (hK.sub hL) hDc,hKL,
      circleIntegral.integral_const_mul,hKformula,hLformula,hDformula]
    simp only [smul_eq_mul]
    field_simp [Real.pi_ne_zero,Complex.I_ne_zero]
  have hFb (y : ℂ) (hy : y∈sphere c R) : ‖F y‖ ≤ (2*M/R^3)*‖w-c‖^2 := by
    have he : F y=(w-c)^2/((y-w)*(y-c)^2)*f y := by
      unfold F K L D
      field_simp [hyw y hy,hyc y hy]
      ring
    rw [he,norm_mul,norm_div,norm_pow,norm_mul,norm_pow,hSphere y hy]
    have hp : 0<‖y-w‖*R^2 := mul_pos (lt_of_lt_of_le (by linarith) (hDist y hy)) (sq_pos_of_pos hR)
    have hDen : R^3/2≤‖y-w‖*R^2 := by nlinarith [mul_le_mul_of_nonneg_right (hDist y hy) (sq_nonneg R)]
    have h1 : ‖w-c‖^2/(‖y-w‖*R^2)≤2*‖w-c‖^2/R^3 := by
      have h := div_le_div_of_nonneg_left (sq_nonneg ‖w-c‖) (by positivity : 0<R^3/2) hDen
      convert h using 1 <;> ring
    calc
      _ ≤ (2*‖w-c‖^2/R^3)*M := mul_le_mul h1 (hB y hy) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hFb
  rw [hEq] at h
  convert h using 1 <;> field_simp <;> ring

/-- Uniform derivative bound from the same scalar Cauchy circle. -/
theorem continuumScalarDerivativeUniform (f : ℂ → ℂ) (c : ℂ) (R M : ℝ)
    (hR : 0<R) (hM : 0≤M) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hB : ∀ y∈sphere c R,‖f y‖≤M) : ‖deriv f c‖≤M/R := by
  have h := hf.deriv_eq_smul_circleIntegral hR
  have hEq : (2*Real.pi*Complex.I:ℂ)⁻¹ • (∮ z in C(c,R), (1/(z-c)^2) • f z)=deriv f c := by
    rw [h]
    simp only [smul_eq_mul]
    field_simp [Real.pi_ne_zero,Complex.I_ne_zero]
  have hb (z : ℂ) (hz : z∈sphere c R) : ‖(1/(z-c)^2:ℂ) • f z‖≤M/R^2 := by
    have hrz : ‖z-c‖=R := by simpa [mem_sphere,dist_eq_norm] using hz
    rw [norm_smul,norm_div,norm_one,norm_pow,hrz]
    exact (mul_le_mul_of_nonneg_left (hB z hz) (by positivity)).trans_eq (by ring)
  have hC := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hb
  rw [hEq] at hC
  convert hC using 1 <;> field_simp <;> ring

end MolecularGround
