module
public import MolecularGround.Analysis.ContinuumRealWarpDerivative
public import MolecularGround.Analysis.ContinuumWarpJetAlgebra
public import MolecularGround.Analysis.ContinuumPhysicalContourCoefficients
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumClassicalJet (u : R3→ℂ) (x : R3) : Option (Fin 3)→ℂ
  | none => u x
  | some i => partialDeriv i u x

theorem continuumDirection_smul (x : R3) (hx : x≠0) : ‖x‖ • continuumDirection x=x := by
  unfold continuumDirection
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),one_smul]

theorem continuumDirection_sumsq (x : R3) (hx : x≠0) : ∑ i : Fin 3,(continuumDirection x i)^2=1 := by
  have hn := continuumDirection_norm x hx
  rw [EuclideanSpace.norm_eq] at hn
  have he := congrArg (fun r : ℝ=>r^2) hn
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))] at he
  simpa [Real.norm_eq_abs,sq_abs] using he

theorem continuumRealWarp_classicalJet (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ)
    (u : R3→ℂ) (hu : ContDiff ℝ ∞ u) (x : R3) (hx : x≠0) :
    let L := continuumRealWarpScale θ σ x
    let X := continuumRealWarpMap θ σ x
    let dir := continuumDirection x
    let v := continuumClassicalJet u X
    let K := ((σ*deriv θ ‖x‖*L:ℝ):ℂ)*(v none+(L:ℂ)*(‖x‖:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*v (some i)))
    continuumClassicalJet (continuumRealWarp θ σ u) x=continuumWarpJet (L:ℂ) K dir v := by
  intro L X dir v K
  have hDx : fderiv ℝ u X x=(‖x‖:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*v (some i)) := by
    have he : x=‖x‖ • dir := (continuumDirection_smul x hx).symm
    nth_rw 1 [he]
    rw [map_smul,Complex.real_smul,fderiv_apply_eq_sum]
    simp only [continuumClassicalJet,v,Complex.real_smul]
  funext j
  cases j with
  | none => simp [continuumClassicalJet,continuumWarpJet,continuumRealWarp,Complex.real_smul,v,L,X]
  | some i =>
    simp only [continuumClassicalJet,continuumWarpJet]
    rw [continuumRealWarp_partialDeriv θ hθ σ u hu x hx i]
    change L^2 • partialDeriv i u X+(σ*deriv θ ‖x‖*L*(‖x‖⁻¹*x i)) • (u X+L • fderiv ℝ u X x)=_
    rw [hDx]
    unfold K v dir continuumDirection
    simp [continuumClassicalJet,Complex.real_smul,Complex.ofReal_mul]
    ring

end MolecularGround
