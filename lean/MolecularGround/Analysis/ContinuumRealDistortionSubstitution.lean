module
public import MolecularGround.Analysis.ContinuumRealDistortion
public import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- Every ray cutoff where the distortion is the identity is preserved
by the real increasing diffeomorphism. -/
theorem continuumRealDistortion_image_Ioi (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hθB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : θ R=0) :
    continuumRealDistortion θ σ '' Ioi R=Ioi R := by
  let φ := continuumRealDistortion θ σ
  have hm := continuumRealDistortion_strictMono θ hθ σ T M hT hM hsmall hθB hτ
  have hsur := continuumRealDistortion_surjective θ hθ σ M hM hθB
  have he : φ R=R := continuumRealDistortion_eq_id θ σ R hflat
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change R<φ x
    rw [←he]
    exact hm hx
  · intro hy
    obtain ⟨x,rfl⟩ := hsur y
    refine ⟨x,?_,rfl⟩
    change R<x
    apply hm.lt_iff_lt.mp
    change φ R<φ x

    rw [he]
    exact hy

theorem continuumRealDistortion_integral_substitution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hθB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : θ R=0)
    (f : ℝ → F) :
    (∫ x in Ioi R, f x) =
      ∫ x in Ioi R, continuumRealDistortionSlope θ σ x • f (continuumRealDistortion θ σ x) := by
  have hm := continuumRealDistortion_strictMono θ hθ σ T M hT hM hsmall hθB hτ
  have hpos (x : ℝ) : 0<continuumRealDistortionSlope θ σ x :=
    (show 0<Real.exp (-(|σ| * M))/2 by positivity).trans_le
      (continuumRealDistortion_slope_bounds θ σ x T M hT hM hsmall (hθB x) (hτ x)).1
  have h := integral_image_eq_integral_abs_deriv_smul (s:=Ioi R) (f:=continuumRealDistortion θ σ)
    (f':=continuumRealDistortionSlope θ σ) measurableSet_Ioi
    (fun x _=>(continuumRealDistortion_hasDerivAt θ hθ σ x).hasDerivWithinAt) hm.injective.injOn f
  rw [continuumRealDistortion_image_Ioi θ hθ σ T M R hT hM hsmall hθB hτ hflat] at h
  simpa only [abs_of_pos (hpos _)] using h

theorem continuumRealDistortion_integrable_substitution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hθB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : θ R=0)
    (f : ℝ → F) :
    IntegrableOn f (Ioi R) ↔
      IntegrableOn (fun x=>continuumRealDistortionSlope θ σ x • f (continuumRealDistortion θ σ x)) (Ioi R) := by
  have hm := continuumRealDistortion_strictMono θ hθ σ T M hT hM hsmall hθB hτ
  have hpos (x : ℝ) : 0<continuumRealDistortionSlope θ σ x :=
    (show 0<Real.exp (-(|σ| * M))/2 by positivity).trans_le
      (continuumRealDistortion_slope_bounds θ σ x T M hT hM hsmall (hθB x) (hτ x)).1
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s:=Ioi R) (f:=continuumRealDistortion θ σ)
    (f':=continuumRealDistortionSlope θ σ) measurableSet_Ioi
    (fun x _=>(continuumRealDistortion_hasDerivAt θ hθ σ x).hasDerivWithinAt) hm.injective.injOn f
  rw [continuumRealDistortion_image_Ioi θ hθ σ T M R hT hM hsmall hθB hτ hflat] at h
  simpa only [abs_of_pos (hpos _)] using h

end MolecularGround
