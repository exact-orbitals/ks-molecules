module
public import MolecularGround.Analysis.ContinuumRealDistortionSubstitution
public import MolecularGround.Analysis.ContinuumRadialNormDerivative
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumRealWarpScale (θ : ℝ→ℝ) (σ : ℝ) (x : R3) : ℝ :=
  Real.exp (σ*θ ‖x‖)

def continuumRealWarpMap (θ : ℝ→ℝ) (σ : ℝ) (x : R3) : R3 :=
  continuumRealWarpScale θ σ x • x

def continuumRealWarp (θ : ℝ→ℝ) (σ : ℝ) (u : R3→ℂ) (x : R3) : ℂ :=
  continuumRealWarpScale θ σ x • u (continuumRealWarpMap θ σ x)

theorem continuumRealWarpScale_pos (θ : ℝ→ℝ) (σ : ℝ) (x : R3) :
    0<continuumRealWarpScale θ σ x := Real.exp_pos _

theorem continuumRealWarpScale_hasFDerivAt (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ : ℝ) (x : R3) (hx : x≠0) :
    HasFDerivAt (continuumRealWarpScale θ σ)
      ((σ*deriv θ ‖x‖*continuumRealWarpScale θ σ x) • (‖x‖⁻¹ • innerSL ℝ x)) x := by
  unfold continuumRealWarpScale
  have h := (((hθ.differentiable (by simp) ‖x‖).hasDerivAt.const_mul σ).exp).comp_hasFDerivAt x (continuumNorm_hasFDerivAt x hx)
  refine h.congr_fderiv ?_
  ext y
  simp [smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

theorem continuumRealWarpScale_smooth (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ R : ℝ) (hR : 0<R) (hf : ∀ r≤R,θ r=0) : ContDiff ℝ ∞ (continuumRealWarpScale θ σ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · have hEq : continuumRealWarpScale θ σ =ᶠ[𝓝 x] (fun _=>1) := by
      have hN : ball (0:R3) R∈𝓝 x := by rw [hx];exact ball_mem_nhds _ hR
      filter_upwards [hN] with y hy
      unfold continuumRealWarpScale
      have hyN : ‖y‖<R := by simpa [mem_ball,dist_zero_right] using hy
      rw [hf ‖y‖ hyN.le,mul_zero,Real.exp_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · have hn : ContDiffAt ℝ ∞ (norm : R3→ℝ) x := ContDiffAt.norm ℝ contDiffAt_id hx
    unfold continuumRealWarpScale
    exact (contDiffAt_const.mul (hθ.contDiffAt.comp x hn)).exp

theorem continuumRealWarpMap_smooth (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ R : ℝ) (hR : 0<R) (hf : ∀ r≤R,θ r=0) : ContDiff ℝ ∞ (continuumRealWarpMap θ σ) := by
  have hScale := continuumRealWarpScale_smooth θ hθ σ R hR hf
  exact hScale.smul contDiff_id

theorem continuumRealWarp_smooth (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ R : ℝ) (hR : 0<R) (hf : ∀ r≤R,θ r=0) (u : R3→ℂ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (continuumRealWarp θ σ u) := by
  have hScale := continuumRealWarpScale_smooth θ hθ σ R hR hf
  exact hScale.smul (hu.comp (continuumRealWarpMap_smooth θ hθ σ R hR hf))

end MolecularGround
