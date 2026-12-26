module
public import MolecularGround.Analysis.ContinuumRealWarpL2
public import MolecularGround.Analysis.L2Limit
open MeasureTheory Set Filter
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarpCompose_limit {K : Set R3} {u : ℕ→R3→ℂ} {f : R3→ℂ}
    (h : L2Limit K u f) (hum : ∀ k,Measurable (u k)) (hfm : Measurable f)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0) :
    L2Limit univ (fun k x=>u k (continuumRealWarpMap θ σ x)) (fun x=>f (continuumRealWarpMap θ σ x)) := by
  let c := Real.exp (-(|σ| * M))^3/2
  have hU (k : ℕ) := continuumRealWarpCompose_memLp_normSq θ hθ σ T M R hR hT hM hsmall hB hτ hflat
    (u k) (hum k) (h.memLp k)
  have hF := continuumRealWarpCompose_memLp_normSq θ hθ σ T M R hR hT hM hsmall hB hτ hflat f hfm h.memLp_limit
  apply L2Limit.of_integral_sq_sub (fun k=>(hU k).1) hF.1
  have ht := h.tendsto_integral_sq_sub
  have ht' : Tendsto (fun k=>c⁻¹*(∫ x,‖u k x-f x‖^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ht
  apply squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) _ ht'
  intro k
  have hb := (continuumRealWarpCompose_memLp_normSq θ hθ σ T M R hR hT hM hsmall hB hτ hflat
    (fun x=>u k x-f x) ((hum k).sub hfm) ((h.memLp k).sub h.memLp_limit)).2
  exact hb

theorem continuumRealWarpScale_measurable (θ : ℝ→ℝ) (hθ : Measurable θ) (σ : ℝ) :
    Measurable (continuumRealWarpScale θ σ) := by
  unfold continuumRealWarpScale
  exact Real.continuous_exp.measurable.comp (measurable_const.mul (hθ.comp measurable_norm))

theorem continuumRealWarp_limit {K : Set R3} {u : ℕ→R3→ℂ} {f : R3→ℂ}
    (h : L2Limit K u f) (hum : ∀ k,Measurable (u k)) (hfm : Measurable f)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0) :
    L2Limit univ (fun k=>continuumRealWarp θ σ (u k)) (continuumRealWarp θ σ f) := by
  have hC := continuumRealWarpCompose_limit h hum hfm θ hθ σ T M R hR hT hM hsmall hB hτ hflat
  apply hC.smul (continuumRealWarpScale_measurable θ hθ.continuous.measurable σ).aestronglyMeasurable (C:=Real.exp (|σ| * M))
  intro x hx
  rw [abs_of_pos (continuumRealWarpScale_pos θ σ x)]
  exact (continuumRealWarpScale_bounds θ σ M hB x).2

end MolecularGround
