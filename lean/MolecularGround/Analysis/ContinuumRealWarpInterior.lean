module
public import MolecularGround.Analysis.ContinuumRealWarpCartesianSubstitution
public import MolecularGround.Analysis.ContinuumRealWarpDensity
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarpScale_eq_one (θ : ℝ→ℝ) (σ R : ℝ) (hflat : ∀ r≤R,θ r=0)
    (x : R3) (hx : ‖x‖≤R) : continuumRealWarpScale θ σ x=1 := by
  unfold continuumRealWarpScale
  rw [hflat _ hx,mul_zero,Real.exp_zero]

theorem continuumRealWarpMap_eq_id (θ : ℝ→ℝ) (σ R : ℝ) (hflat : ∀ r≤R,θ r=0)
    (x : R3) (hx : ‖x‖≤R) : continuumRealWarpMap θ σ x=x := by
  unfold continuumRealWarpMap
  rw [continuumRealWarpScale_eq_one θ σ R hflat x hx,one_smul]

theorem continuumRealWarp_eq_id (θ : ℝ→ℝ) (σ R : ℝ) (hflat : ∀ r≤R,θ r=0)
    (u : R3→ℂ) (x : R3) (hx : ‖x‖≤R) : continuumRealWarp θ σ u x=u x := by
  unfold continuumRealWarp
  rw [continuumRealWarpScale_eq_one θ σ R hflat x hx,continuumRealWarpMap_eq_id θ σ R hflat x hx,one_smul]

theorem continuumRealDistortionSlope_eq_one (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ R : ℝ) (hflat : ∀ r≤R,θ r=0) (r : ℝ) (hr : r≤R) :
    continuumRealDistortionSlope θ σ r=1 := by
  have hU : UniqueDiffWithinAt ℝ (Iic R) r := uniqueDiffOn_Iic R r hr
  have hD : HasDerivWithinAt θ 0 (Iic R) r :=
    (hasDerivWithinAt_const r (Iic R) (0:ℝ)).congr (fun t ht=>hflat t ht) (hflat r hr)
  have hD' : HasDerivWithinAt θ (deriv θ r) (Iic R) r :=
    (hθ.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt
  have hd := (hD'.derivWithin hU).symm.trans (hD.derivWithin hU)
  unfold continuumRealDistortionSlope
  rw [hflat r hr,hd]
  simp

theorem continuumRealWarp_classicalJet_eq_id (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ R : ℝ) (hR : 0<R) (hflat : ∀ r≤R,θ r=0)
    (u : R3→ℂ) (hu : ContDiff ℝ ∞ u) (x : R3) (hx : ‖x‖≤R) :
    continuumClassicalJet (continuumRealWarp θ σ u) x=continuumClassicalJet u x := by
  by_cases hx0 : x=0
  · have hN : continuumRealWarp θ σ u=ᶠ[𝓝 x] u := by
      have hb : ball (0:R3) R∈𝓝 x := by rw [hx0];exact ball_mem_nhds _ hR
      filter_upwards [hb] with y hy
      have hNy : ‖y‖<R := by simpa [mem_ball,dist_zero_right] using hy
      exact continuumRealWarp_eq_id θ σ R hflat u y hNy.le
    funext j
    cases j with
    | none => exact hN.eq_of_nhds
    | some i =>
      simp only [continuumClassicalJet,partialDeriv]
      rw [hN.fderiv_eq]
  · rw [continuumRealWarp_classicalJet θ hθ σ u hu x hx0]
    have hd : deriv θ ‖x‖=0 := by
      have h := continuumRealDistortionSlope_eq_one θ hθ 1 R hflat ‖x‖ hx
      unfold continuumRealDistortionSlope at h
      rw [hflat _ hx] at h
      simp at h
      exact h.resolve_left hx0
    rw [continuumRealWarpScale_eq_one θ σ R hflat x hx,continuumRealWarpMap_eq_id θ σ R hflat x hx,hd]
    funext j
    cases j <;> simp [continuumWarpJet]

theorem continuumRealWarpCartesian_substitution_full (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hθB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (f : R3→ℂ) (hfm : Measurable f) (hf : Integrable f volume) :
    Integrable (continuumRealWarpCartesianFn θ σ f) volume ∧
      (∫ x,continuumRealWarpCartesianFn θ σ f x)=∫ x,f x := by
  obtain ⟨hExt,hEq⟩ := continuumRealWarpCartesian_substitution θ hθ σ T M R hR.le hT hM hsmall hθB hτ (hflat R le_rfl) f hfm hf.integrableOn
  have hInEq : Set.EqOn (continuumRealWarpCartesianFn θ σ f) f (continuumExteriorSet R)ᶜ := by
    intro x hx
    have hNx : ‖x‖≤R := by simpa [continuumExteriorSet] using hx
    unfold continuumRealWarpCartesianFn continuumRealWarpJacobian
    rw [continuumRealWarpScale_eq_one θ σ R hflat x hNx,continuumRealDistortionSlope_eq_one θ hθ σ R hflat ‖x‖ hNx,
      continuumRealWarpMap_eq_id θ σ R hflat x hNx]
    simp
  have hIn : IntegrableOn (continuumRealWarpCartesianFn θ σ f) (continuumExteriorSet R)ᶜ :=
    hf.integrableOn.congr_fun hInEq.symm (continuumExteriorSet_measurable R).compl
  have hAll := hExt.union hIn
  rw [union_compl_self,integrableOn_univ] at hAll
  refine ⟨hAll,?_⟩
  have he := integral_add_compl (continuumExteriorSet_measurable R) hAll
  have hfE := integral_add_compl (continuumExteriorSet_measurable R) hf
  rw [←he,←hfE,hEq]
  congr 1
  exact setIntegral_congr_fun (continuumExteriorSet_measurable R).compl hInEq

end MolecularGround
