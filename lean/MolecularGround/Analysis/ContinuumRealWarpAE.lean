module
public import MolecularGround.Analysis.ContinuumRealWarpH1Pairing
open MeasureTheory Set Filter
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarp_congr_ae (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (u v : R3→ℂ) (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (he : u=ᵐ[volume] v) :
    continuumRealWarp θ σ u=ᵐ[volume] continuumRealWarp θ σ v := by
  have h := continuumRealWarpCompose_memLp_normSq θ hθ σ T M R hR hT hM hsmall hB hτ hflat
    (fun x=>u x-v x) (hum.sub hvm) (hu.sub hv)
  have hz : (∫ x,‖u x-v x‖^2)=0 := integral_eq_zero_of_ae (he.mono fun x hx=>by change ‖u x-v x‖^2=0;rw [hx,sub_self];simp)
  dsimp only at h
  rw [hz,mul_zero] at h
  have hz' : (∫ x,‖u (continuumRealWarpMap θ σ x)-v (continuumRealWarpMap θ σ x)‖^2)=0 :=
    le_antisymm h.2 (integral_nonneg fun _=>sq_nonneg _)
  have hI := h.1.integrable_norm_pow two_ne_zero
  have hAe := (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hI).1 hz'
  filter_upwards [hAe] with x hx
  have hN : ‖u (continuumRealWarpMap θ σ x)-v (continuumRealWarpMap θ σ x)‖=0 := by
    change ‖u (continuumRealWarpMap θ σ x)-v (continuumRealWarpMap θ σ x)‖^2=0 at hx
    nlinarith
  have hEq := sub_eq_zero.mp (norm_eq_zero.mp hN)
  unfold continuumRealWarp
  rw [hEq]

end MolecularGround
