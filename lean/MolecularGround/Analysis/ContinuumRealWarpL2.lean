module
public import MolecularGround.Analysis.ContinuumRealWarpInterior
open MeasureTheory Set Filter
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarpScale_bounds (θ : ℝ→ℝ) (σ M : ℝ)
    (hB : ∀ r,|θ r|≤M) (x : R3) :
    Real.exp (-(|σ| * M))≤continuumRealWarpScale θ σ x ∧
      continuumRealWarpScale θ σ x≤Real.exp (|σ| * M) := by
  have h := mul_le_mul_of_nonneg_left (hB ‖x‖) (abs_nonneg σ)
  rw [←abs_mul] at h
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1,Real.exp_le_exp.mpr (abs_le.mp h).2⟩

theorem continuumRealWarpJacobian_lower (θ : ℝ→ℝ) (σ T M : ℝ)
    (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (x : R3) :
    Real.exp (-(|σ| * M))^3/2≤continuumRealWarpJacobian θ σ x := by
  have hL := (continuumRealWarpScale_bounds θ σ M hB x).1
  have hP := (continuumRealDistortion_slope_bounds θ σ ‖x‖ T M hT hM hsmall (hB ‖x‖) (hτ ‖x‖)).1
  unfold continuumRealWarpJacobian
  have h := mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) hL 2) hP (by positivity) (sq_nonneg _)
  convert h using 1
  ring

theorem continuumRealWarpCompose_memLp_normSq (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (u : R3→ℂ) (hum : Measurable u) (hu : MemLp u 2 volume) :
    let c := Real.exp (-(|σ| * M))^3/2
    MemLp (fun x=>u (continuumRealWarpMap θ σ x)) 2 volume ∧
      (∫ x,‖u (continuumRealWarpMap θ σ x)‖^2)≤c⁻¹*(∫ x,‖u x‖^2) := by
  intro c
  have hc : 0<c := by unfold c;positivity
  have hm : Measurable (fun x=>u (continuumRealWarpMap θ σ x)) :=
    hum.comp ((continuumRealWarpMap_smooth θ hθ σ R hR hflat).continuous.measurable)
  let f : R3→ℂ := fun x=>((‖u x‖^2:ℝ):ℂ)
  have hfm : Measurable f := Complex.continuous_ofReal.measurable.comp (hum.norm.pow_const 2)
  have hf : Integrable f volume := (hu.integrable_norm_pow two_ne_zero).ofReal
  obtain ⟨hI,hEq⟩ := continuumRealWarpCartesian_substitution_full θ hθ σ T M R hR hT hM hsmall hB hτ hflat f hfm hf
  let F : R3→ℝ := fun x=>continuumRealWarpJacobian θ σ x*‖u (continuumRealWarpMap θ σ x)‖^2
  have he : continuumRealWarpCartesianFn θ σ f=fun x=>((F x:ℝ):ℂ) := by
    funext x
    unfold continuumRealWarpCartesianFn f F
    rw [Complex.real_smul,Complex.ofReal_mul]
  rw [he] at hI hEq
  have hI' : Integrable F volume := hI.re
  have hEq' : (∫ x,F x)=∫ x,‖u x‖^2 := by
    have hh := congrArg Complex.re hEq
    change RCLike.re (∫ x,(F x:ℂ))=RCLike.re (∫ x,f x) at hh
    rw [←integral_re hI,←integral_re hf] at hh
    change (∫ x,((F x:ℝ):ℂ).re) = ∫ x,((‖u x‖^2:ℝ):ℂ).re at hh
    simpa only [Complex.ofReal_re] using hh
  have hBd : ∀ x,‖u (continuumRealWarpMap θ σ x)‖^2≤c⁻¹*F x := by
    intro x
    have hJ := continuumRealWarpJacobian_lower θ σ T M hT hM hsmall hB hτ x
    change c≤continuumRealWarpJacobian θ σ x at hJ
    have h := mul_le_mul_of_nonneg_right hJ (sq_nonneg ‖u (continuumRealWarpMap θ σ x)‖)
    unfold F
    apply (le_inv_mul_iff₀ hc).2
    simpa [mul_comm] using h
  have hU : Integrable (fun x=>‖u (continuumRealWarpMap θ σ x)‖^2) volume := by
    apply (hI'.const_mul c⁻¹).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hBd x
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hU,?_⟩
  have h := integral_mono hU (hI'.const_mul c⁻¹) hBd
  rwa [integral_const_mul,hEq'] at h

end MolecularGround
