module

public import MolecularGround.Analysis.ContinuumBilinearFormSymmetry
public import MolecularGround.Analysis.ContinuumWeightedSourceNorm

open MeasureTheory Filter Set
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section
namespace MolecularGround

def continuumInverseRadiusMass (f : R3 → ℂ) (x : R3) : ℝ := (Real.sqrt ‖x‖)⁻¹*‖f x‖
def continuumRadiusMass (f : R3 → ℂ) (x : R3) : ℝ := Real.sqrt ‖x‖*‖f x‖

/-- Direct bilinear threshold pairing: place the radius factor on either
H¹ resolvent or source, regardless of whether another factor is
only locally square-integrable. -/
theorem continuumThresholdPairing_bound (f s : R3 → ℂ) (θ τ : ℝ → ℝ) (T : ℝ)
    (hT : 0≤T) (hτ : ∀ r,|τ r|≤T)
    (hf : MemLp (continuumInverseRadiusMass f) 2 volume) (hs : MemLp (continuumRadiusMass s) 2 volume) :
    ‖∫ x,f x*continuumContourQP (θ ‖x‖) (τ ‖x‖)*s x‖≤(1+T)*(‖hf.toLp _‖*‖hs.toLp _‖) := by
  apply continuumWeightedSource_bound _ _ _ hf hs (1+T) (by positivity)
  filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
  have hx' : x≠0 := by simpa using hx
  have hr : 0<‖x‖ := norm_pos_iff.2 hx'
  have hq : ‖continuumContourQP (θ ‖x‖) (τ ‖x‖)‖≤1+T := (continuumContourQP_norm (θ ‖x‖) (τ ‖x‖)).2.trans (by linarith [hτ ‖x‖])
  unfold continuumInverseRadiusMass continuumRadiusMass
  rw [norm_mul,norm_mul]
  have he : (Real.sqrt ‖x‖)⁻¹*‖f x‖*(Real.sqrt ‖x‖*‖s x‖)=‖f x‖*‖s x‖ := by
    field_simp [Real.sqrt_ne_zero'.2 hr]
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (norm_nonneg (f x))) (norm_nonneg (s x))]

/-- The energy term can use the stretched weight on the H¹
resolvent: r exp(-μ(r)) bounded transfers its weighted inverse-radius
mass to radius mass. -/
theorem continuumThresholdRadiusMass_memLp (f : R3 → ℂ) (μ : ℝ → ℝ) (hμ : Continuous μ)
    (C : ℝ) (hC : 0≤C) (hB : ∀ r,0≤r → r*Real.exp (-μ r)≤C)
    (hf : MemLp (fun x => (Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖f x‖) 2 volume) :
    MemLp (continuumRadiusMass f) 2 volume := by
  let a : R3 → ℝ := fun x => ‖x‖*Real.exp (-μ ‖x‖)
  have ha : Continuous a := by unfold a;fun_prop
  have ha' : ∀ x,|a x|≤C := by intro x;rw [abs_of_nonneg (by unfold a;positivity)];exact hB _ (norm_nonneg _)
  have h := memLp_smul_of_bounded ha.aestronglyMeasurable ha' hf
  refine (memLp_congr_ae ?_).1 h
  filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
  have hx' : x≠0 := by simpa using hx
  have hp : 0<‖x‖ := norm_pos_iff.2 hx'
  have hS := Real.sqrt_ne_zero'.2 hp
  unfold a continuumRadiusMass
  rw [smul_eq_mul,Real.exp_neg]
  field_simp [hS,Real.exp_ne_zero]
  rw [Real.sq_sqrt hp.le]

/-- Quantitative version of radius-mass transfer, with no dependence on E. -/
theorem continuumThresholdRadiusMass_norm (f : R3 → ℂ) (μ : ℝ → ℝ) (hμ : Continuous μ)
    (C : ℝ) (hC : 0≤C) (hB : ∀ r,0≤r → r*Real.exp (-μ r)≤C)
    (hf : MemLp (fun x => (Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖f x‖) 2 volume) :
    ‖(continuumThresholdRadiusMass_memLp f μ hμ C hC hB hf).toLp _‖≤C*‖hf.toLp _‖ := by
  let hs := continuumThresholdRadiusMass_memLp f μ hμ C hC hB hf
  have hsq : ‖hs.toLp _‖^2≤C^2*‖hf.toLp _‖^2 := by
    rw [Lp.norm_toLp,Lp.norm_toLp,toReal_eLpNorm_sq hs,toReal_eLpNorm_sq hf,←integral_const_mul]
    apply integral_mono_ae (hs.integrable_norm_pow two_ne_zero) ((hf.integrable_norm_pow two_ne_zero).const_mul _)
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    have hx' : x≠0 := by simpa using hx
    have hr := norm_pos_iff.2 hx'
    have h0 : 0≤(Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖f x‖ := by positivity
    have he : continuumRadiusMass f x=(‖x‖*Real.exp (-μ ‖x‖))*((Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖f x‖) := by
      unfold continuumRadiusMass
      rw [Real.exp_neg]
      field_simp [Real.sqrt_ne_zero'.2 hr,Real.exp_ne_zero]
      rw [Real.sq_sqrt hr.le]
      ring
    have hle : continuumRadiusMass f x≤C*((Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖f x‖) := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (hB _ (norm_nonneg _)) h0
    have hN : 0≤continuumRadiusMass f x := by unfold continuumRadiusMass;positivity
    rw [Real.norm_of_nonneg hN,Real.norm_of_nonneg h0,←mul_pow]
    exact pow_le_pow_left₀ hN hle 2
  exact le_of_sq_le_sq (by simpa [mul_pow] using hsq) (by positivity)

end MolecularGround
