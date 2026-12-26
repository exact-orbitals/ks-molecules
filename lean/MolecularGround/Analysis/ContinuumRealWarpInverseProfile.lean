module
public import MolecularGround.Analysis.ContinuumRealWarpInverseRadius
public import MolecularGround.Analysis.ContinuumRealWarpInterior
open Set Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealDistortion_slope_pos (θ : ℝ→ℝ)
    (σ T M r : ℝ) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) :
    0<continuumRealDistortionSlope θ σ r :=
  (show 0<Real.exp (-(|σ| * M))/2 by positivity).trans_le
    (continuumRealDistortion_slope_bounds θ σ r T M hT hM hsmall (hB r) (hτ r)).1

theorem continuumRealWarpInverseProfile_exists (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/4)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0) :
    ∃ η : ℝ→ℝ, ContDiff ℝ ∞ η ∧ (∀ r,|η r|≤M) ∧ (∀ r,|r*deriv η r|≤2*T) ∧
      (∀ r≤R,η r=0) ∧ (∀ r,continuumRealDistortion θ σ (continuumRealDistortion η σ r)=r) ∧
      (∀ r,continuumRealDistortion η σ (continuumRealDistortion θ σ r)=r) ∧
      ∀ r,θ (continuumRealDistortion η σ r)+η r=0 := by
  have hsmall' : |σ| * T≤1/2 := hsmall.trans (by norm_num)
  let e := continuumRealDistortionOrderIso θ hθ σ T M hT hM hsmall' hB hτ
  let ψ : ℝ→ℝ := e.symm
  let η := fun r=> -θ (ψ r)
  have hψ := continuumRealDistortionOrderIso_inverse_smooth θ hθ σ T M hT hM hsmall' hB hτ
  change ContDiff ℝ ∞ ψ at hψ
  have hη : ContDiff ℝ ∞ η := (hθ.comp hψ).neg
  have hL (r : ℝ) : continuumRealDistortion θ σ (ψ r)=r := e.apply_symm_apply r
  have hRt (r : ℝ) : ψ (continuumRealDistortion θ σ r)=r := e.symm_apply_apply r
  have hψD (r : ℝ) : HasDerivAt ψ (continuumRealDistortionSlope θ σ (ψ r))⁻¹ r :=
    continuumOrderIso_inverse_hasDerivAt e (continuumRealDistortionSlope θ σ)
      (continuumRealDistortion_hasDerivAt θ hθ σ)
      (fun r=>(continuumRealDistortion_slope_pos θ σ T M r hT hM hsmall' hB hτ).ne') r
  have hηD (r : ℝ) : deriv η r= -(deriv θ (ψ r)*(continuumRealDistortionSlope θ σ (ψ r))⁻¹) :=
    (((hθ.differentiable (by simp) (ψ r)).hasDerivAt.comp r (hψD r)).neg).deriv
  have hφ : ∀ r,continuumRealDistortion η σ r=ψ r := by
    intro r
    have he := hL r
    unfold continuumRealDistortion at he ⊢
    unfold η
    rw [show σ*(-θ (ψ r))= -(σ*θ (ψ r)) by ring,Real.exp_neg]
    nth_rw 1 [←he]
    rw [mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),mul_one]
  refine ⟨η,hη,fun r=>by simpa [η] using hB (ψ r),?_,?_,?_,?_,?_⟩
  · intro r
    have h := hL r
    unfold continuumRealDistortion at h
    have hn : 1/2≤1+σ*ψ r*deriv θ (ψ r) := by
      have hh := mul_le_mul_of_nonneg_left (hτ (ψ r)) (abs_nonneg σ)
      rw [←abs_mul,←mul_assoc] at hh
      have hh' := hh.trans hsmall'
      linarith [(abs_le.mp hh').1]
    rw [hηD]
    have he : r*(-(deriv θ (ψ r)*(continuumRealDistortionSlope θ σ (ψ r))⁻¹)) =
        -(ψ r*deriv θ (ψ r)/(1+σ*ψ r*deriv θ (ψ r))) := by
      nth_rw 1 [←h]
      unfold continuumRealDistortionSlope
      field_simp [show 1+σ*ψ r*deriv θ (ψ r)≠0 by linarith,Real.exp_ne_zero]
    rw [he,abs_neg,abs_div,abs_of_nonneg (by linarith : 0≤1+σ*ψ r*deriv θ (ψ r))]
    apply (div_le_iff₀ (by linarith : 0<1+σ*ψ r*deriv θ (ψ r))).2
    exact (hτ (ψ r)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0≤2*T)])
  · intro r hr
    have he : ψ r=r := by
      have h := continuumRealDistortion_eq_id θ σ r (hflat r hr)
      exact (congrArg ψ h.symm).trans (hRt r)
    simp [η,he,hflat r hr]
  · intro r
    rw [hφ,hL]
  · intro r
    rw [hφ,hRt]
  · intro r
    rw [hφ]
    simp [η]

end MolecularGround
