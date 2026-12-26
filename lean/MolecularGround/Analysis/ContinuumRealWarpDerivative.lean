module
public import MolecularGround.Analysis.ContinuumRealWarp
public import MolecularGround.Analysis.ContinuumContourDensity
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarp_fderiv_apply (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ)
    (u : R3→ℂ) (hu : ContDiff ℝ ∞ u) (x y : R3) (hx : x≠0) :
    let L := continuumRealWarpScale θ σ x
    let X := continuumRealWarpMap θ σ x
    let D := fderiv ℝ u X
    fderiv ℝ (continuumRealWarp θ σ u) x y =
      L^2 • D y +
        (σ*deriv θ ‖x‖*L* (‖x‖⁻¹*inner ℝ x y)) • (u X+L • D x) := by
  intro L X D
  have hScale := continuumRealWarpScale_hasFDerivAt θ hθ σ x hx
  have hMap := hScale.smul (hasFDerivAt_id x)
  have hU := (hu.differentiable (by simp) X).hasFDerivAt.comp x hMap
  have hWarp := hScale.smul hU
  change HasFDerivAt (continuumRealWarp θ σ u) _ x at hWarp
  rw [hWarp.fderiv]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
    map_add,map_smul,smul_add,smul_smul]
  simp [L,X,D,continuumRealWarpMap,Function.comp_apply,id_eq,Complex.real_smul]
  ring

theorem continuumRealWarp_partialDeriv (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ)
    (u : R3→ℂ) (hu : ContDiff ℝ ∞ u) (x : R3) (hx : x≠0) (i : Fin 3) :
    let L := continuumRealWarpScale θ σ x
    let X := continuumRealWarpMap θ σ x
    partialDeriv i (continuumRealWarp θ σ u) x =
      L^2 • partialDeriv i u X +
        (σ*deriv θ ‖x‖*L*(‖x‖⁻¹*x i)) • (u X+L • fderiv ℝ u X x) := by
  intro L X
  unfold partialDeriv
  rw [continuumRealWarp_fderiv_apply θ hθ σ u hu x _ hx]
  simp [EuclideanSpace.inner_single_right,L,X]

end MolecularGround
