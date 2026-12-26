module
public import MolecularGround.Analysis.ContinuumRealDistortionSubstitution
public import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumRealWarpProductFn {α : Type*} (θ : ℝ→ℝ) (σ : ℝ) (f : α×ℝ→ℂ) (p : α×ℝ) : ℂ :=
  continuumRealDistortionSlope θ σ p.2 • f (p.1,continuumRealDistortion θ σ p.2)

theorem continuumRealDistortionSlope_continuous (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ) :
    Continuous (continuumRealDistortionSlope θ σ) := by
  have hd : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  unfold continuumRealDistortionSlope
  fun_prop

theorem continuumRealWarpProduct_measurable {α : Type*} [MeasurableSpace α]
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ) (f : α×ℝ→ℂ) (hf : Measurable f) :
    Measurable (continuumRealWarpProductFn θ σ f) := by
  unfold continuumRealWarpProductFn
  exact ((continuumRealDistortionSlope_continuous θ hθ σ).measurable.comp measurable_snd).smul
    (hf.comp (measurable_fst.prodMk ((continuumRealDistortion_smooth θ hθ σ).continuous.measurable.comp measurable_snd)))

theorem continuumRealWarpProduct_substitution {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hθB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : θ R=0)
    (f : α×ℝ→ℂ) (hfm : Measurable f)
    (hf : Integrable f (μ.prod (volume.restrict (Ioi R)))) :
    Integrable (continuumRealWarpProductFn θ σ f) (μ.prod (volume.restrict (Ioi R))) ∧
      (∫ p,continuumRealWarpProductFn θ σ f p ∂μ.prod (volume.restrict (Ioi R)))=
        ∫ p,f p ∂μ.prod (volume.restrict (Ioi R)) := by
  let ν := volume.restrict (Ioi R)
  let g := continuumRealWarpProductFn θ σ f
  have hgm : AEStronglyMeasurable g (μ.prod ν) :=
    (continuumRealWarpProduct_measurable θ hθ σ f hfm).aestronglyMeasurable
  have hpos (r : ℝ) : 0<continuumRealDistortionSlope θ σ r :=
    (show 0<Real.exp (-(|σ| * M))/2 by positivity).trans_le
      (continuumRealDistortion_slope_bounds θ σ r T M hT hM hsmall (hθB r) (hτ r)).1
  have hGI : Integrable g (μ.prod ν) := by
    apply (integrable_prod_iff hgm).2
    refine ⟨?_,?_⟩
    · filter_upwards [hf.prod_right_ae] with a ha
      exact (continuumRealDistortion_integrable_substitution θ hθ σ T M R hT hM hsmall hθB hτ hflat (fun r=>f (a,r))).1 ha
    · apply hf.norm.integral_prod_left.congr
      filter_upwards with a
      have h := continuumRealDistortion_integral_substitution θ hθ σ T M R hT hM hsmall hθB hτ hflat (fun r=>‖f (a,r)‖)
      rw [h]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r=>by
        unfold g continuumRealWarpProductFn
        change continuumRealDistortionSlope θ σ r • ‖f (a,continuumRealDistortion θ σ r)‖ = ‖continuumRealDistortionSlope θ σ r • f (a,continuumRealDistortion θ σ r)‖
        rw [norm_smul,Real.norm_of_nonneg (hpos r).le,smul_eq_mul]
  refine ⟨hGI,?_⟩
  rw [integral_prod _ hGI,integral_prod _ hf]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a=>(continuumRealDistortion_integral_substitution θ hθ σ T M R hT hM hsmall hθB hτ hflat (fun r=>f (a,r))).symm

end MolecularGround
