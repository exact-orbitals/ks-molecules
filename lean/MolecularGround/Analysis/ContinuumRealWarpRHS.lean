module
public import MolecularGround.Analysis.ContinuumRealWarpCoreForm
public import MolecularGround.Analysis.ContinuumMomentPhysicalSource
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarpRHS_pointwise (θ : ℝ→ℝ) (σ : ℝ) (u g : R3→ℂ) (x : R3) :
    (continuumRealDistortionSlope θ σ ‖x‖:ℂ)*continuumRealWarp θ σ u x*continuumRealWarp θ σ g x =
      continuumRealWarpCartesianFn θ σ (fun y=>u y*g y) x := by
  unfold continuumRealWarpCartesianFn continuumRealWarpJacobian continuumRealWarp
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem continuumRealWarpRHS_eq (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (u g : R3→ℂ) (hum : Measurable u) (hgm : Measurable g) (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x=>(continuumRealDistortionSlope θ σ ‖x‖:ℂ)*continuumRealWarp θ σ u x*continuumRealWarp θ σ g x) volume ∧
    (∫ x,(continuumRealDistortionSlope θ σ ‖x‖:ℂ)*continuumRealWarp θ σ u x*continuumRealWarp θ σ g x)=
      ∫ x,u x*g x := by
  have hI : Integrable (fun x=>u x*g x) volume := memLp_one_iff_integrable.mp (hu.mul hg)
  have hSub := continuumRealWarpCartesian_substitution_full θ hθ σ T M R hR hT hM hsmall hB hτ hflat
    (fun x=>u x*g x) (hum.mul hgm) hI
  simp_rw [continuumRealWarpRHS_pointwise]
  exact hSub

theorem continuumRealWarp_innerSource (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (g : R3→ℂ) (hg : ∀ x,R<‖x‖ → g x=0) :
    continuumRealWarp θ σ g=g := by
  funext x
  by_cases hx : ‖x‖≤R
  · exact continuumRealWarp_eq_id θ σ R hflat g x hx
  · have hr := lt_of_not_ge hx
    have hφ : R<continuumRealDistortion θ σ ‖x‖ := by
      have hm := continuumRealDistortion_strictMono θ hθ σ T M hT hM hsmall hB hτ
      have he := continuumRealDistortion_eq_id θ σ R (hflat R le_rfl)
      rw [←he]
      exact hm hr
    have hn : ‖continuumRealWarpMap θ σ x‖=continuumRealDistortion θ σ ‖x‖ := by
      unfold continuumRealWarpMap continuumRealWarpScale continuumRealDistortion
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),mul_comm]
    unfold continuumRealWarp
    rw [hg x hr,hg _ (hn ▸ hφ),smul_zero]

end MolecularGround
