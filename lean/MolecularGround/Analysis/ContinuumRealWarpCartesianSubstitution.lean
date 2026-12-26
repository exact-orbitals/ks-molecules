module
public import MolecularGround.Analysis.ContinuumExteriorPolarIntegration
public import MolecularGround.Analysis.ContinuumRealWarpProductSubstitution
public import MolecularGround.Analysis.ContinuumRealWarp
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def continuumRealWarpJacobian (θ : ℝ→ℝ) (σ : ℝ) (x : R3) : ℝ :=
  continuumRealWarpScale θ σ x ^ 2*continuumRealDistortionSlope θ σ ‖x‖

def continuumRealWarpCartesianFn (θ : ℝ→ℝ) (σ : ℝ) (f : R3→ℂ) (x : R3) : ℂ :=
  continuumRealWarpJacobian θ σ x • f (continuumRealWarpMap θ σ x)

theorem continuumExteriorPolarFn_measurable (f : R3→ℂ) (hf : Measurable f) :
    Measurable (continuumExteriorPolarFn f) := by
  unfold continuumExteriorPolarFn
  exact ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow_const 2).mul
    (hf.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))

theorem continuumRealWarpCartesian_polar (θ : ℝ→ℝ) (σ : ℝ) (f : R3→ℂ) (p : ContinuumSphere×ℝ)
    (hp : 0<p.2) :
    continuumExteriorPolarFn (continuumRealWarpCartesianFn θ σ f) p=
      continuumRealWarpProductFn θ σ (continuumExteriorPolarFn f) p := by
  have hd : ‖(p.1:R3)‖=1 := by simpa [mem_sphere,dist_zero_right] using p.1.property
  have hn : ‖p.2 • (p.1:R3)‖=p.2 := by rw [norm_smul,Real.norm_of_nonneg hp.le,hd,mul_one]
  unfold continuumExteriorPolarFn continuumRealWarpCartesianFn continuumRealWarpProductFn
    continuumRealWarpJacobian continuumRealWarpMap continuumRealWarpScale continuumRealDistortion
  rw [hn]
  simp only [smul_smul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [mul_comm (Real.exp (σ*θ p.2)) p.2]
  push_cast
  ring

theorem continuumRealWarpCartesian_substitution (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0≤R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hθB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : θ R=0)
    (f : R3→ℂ) (hfm : Measurable f) (hf : IntegrableOn f (continuumExteriorSet R)) :
    IntegrableOn (continuumRealWarpCartesianFn θ σ f) (continuumExteriorSet R) ∧
      (∫ x in continuumExteriorSet R,continuumRealWarpCartesianFn θ σ f x)=
        ∫ x in continuumExteriorSet R,f x := by
  have hI := (continuumExteriorPolar_integrable_iff f R hR).1 hf
  obtain ⟨hG,hEq⟩ := continuumRealWarpProduct_substitution continuumSphereMeasure θ hθ σ T M R hT hM hsmall hθB hτ hflat
    (continuumExteriorPolarFn f) (continuumExteriorPolarFn_measurable f hfm) hI
  have hAE : continuumExteriorPolarFn (continuumRealWarpCartesianFn θ σ f)=ᵐ[continuumSphereMeasure.prod (volume.restrict (Ioi R))]
      continuumRealWarpProductFn θ σ (continuumExteriorPolarFn f) := by
    have hRae : ∀ᵐ p ∂continuumSphereMeasure.prod (volume.restrict (Ioi R)),R<p.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
      exact Filter.Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioi
    filter_upwards [hRae] with p hp
    exact continuumRealWarpCartesian_polar θ σ f p (hR.trans_lt hp)
  refine ⟨(continuumExteriorPolar_integrable_iff _ R hR).2 (hG.congr hAE.symm),?_⟩
  rw [continuumExteriorPolar_integral _ R hR,integral_congr_ae hAE,hEq,←continuumExteriorPolar_integral f R hR]

end MolecularGround
