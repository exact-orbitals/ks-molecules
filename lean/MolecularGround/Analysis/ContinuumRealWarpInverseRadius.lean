module
public import MolecularGround.Analysis.ContinuumRealDistortion
public import Mathlib.Analysis.Calculus.Deriv.Inverse
open Set Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def continuumRealDistortionOrderIso (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M : ℝ) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (continuumRealDistortion θ σ)
    (continuumRealDistortion_strictMono θ hθ σ T M hT hM hsmall hB hτ)
    (continuumRealDistortion_surjective θ hθ σ M hM hB)

theorem continuumOrderIso_inverse_hasDerivAt (e : ℝ ≃o ℝ) (d : ℝ→ℝ)
    (hd : ∀ r,HasDerivAt (e:ℝ→ℝ) (d r) r) (hdne : ∀ r,d r≠0) (r : ℝ) :
    HasDerivAt (e.symm:ℝ→ℝ) (d (e.symm r))⁻¹ r :=
  HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd _) (hdne _) (Eventually.of_forall e.apply_symm_apply)

theorem continuumOrderIso_inverse_smooth (e : ℝ ≃o ℝ) (d : ℝ→ℝ)
    (hd : ∀ r,HasDerivAt (e:ℝ→ℝ) (d r) r) (hdne : ∀ r,d r≠0)
    (hds : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (e.symm:ℝ→ℝ) := by
  have hDeriv : deriv (e.symm:ℝ→ℝ) = fun r=>(d (e.symm r))⁻¹ :=
    funext fun r=>(continuumOrderIso_inverse_hasDerivAt e d hd hdne r).deriv
  have hDiff : Differentiable ℝ (e.symm:ℝ→ℝ) := fun r=>(continuumOrderIso_inverse_hasDerivAt e d hd hdne r).differentiableAt
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa using e.symm.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨hDiff,by simp,?_⟩
    rw [hDeriv]
    exact ((hds.of_le (by simp)).comp ih).inv (fun x=>hdne _)

theorem continuumRealDistortionSlope_smooth (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ) :
    ContDiff ℝ ∞ (continuumRealDistortionSlope θ σ) := by
  have hD : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp hθ).2
  unfold continuumRealDistortionSlope
  fun_prop

theorem continuumRealDistortionOrderIso_inverse_smooth (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M : ℝ) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) :
    let e := continuumRealDistortionOrderIso θ hθ σ T M hT hM hsmall hB hτ
    ContDiff ℝ ∞ (e.symm:ℝ→ℝ) := by
  intro e
  apply continuumOrderIso_inverse_smooth e (continuumRealDistortionSlope θ σ)
  · exact continuumRealDistortion_hasDerivAt θ hθ σ
  · intro r
    exact ((show 0<Real.exp (-(|σ| * M))/2 by positivity).trans_le
      (continuumRealDistortion_slope_bounds θ σ r T M hT hM hsmall (hB r) (hτ r)).1).ne'
  · exact continuumRealDistortionSlope_smooth θ hθ σ

end MolecularGround
