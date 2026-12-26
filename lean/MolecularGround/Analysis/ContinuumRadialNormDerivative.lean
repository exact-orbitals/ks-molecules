module

public import MolecularGround.Analysis.ContinuumRadialPhase

open scoped RealInnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumNorm_hasFDerivAt (x : R3) (hx : x≠0) :
    HasFDerivAt (norm : R3→ℝ) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h0 : ‖x‖≠0 := norm_ne_zero_iff.2 hx
  have hh := ((hasDerivAt_id (‖x‖^2)).sqrt (pow_ne_zero 2 h0)).comp_hasFDerivAt x
    (hasFDerivAt_id x).norm_sq
  simp only [id,Real.sqrt_sq (norm_nonneg _)] at hh
  have heq : ((fun y : ℝ => Real.sqrt y) ∘ fun x : R3 => ‖x‖^2)=norm := by funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hh
  refine hh.congr_fderiv ?_
  ext y
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
  field_simp
  ring

theorem continuumNorm_partialDeriv (x : R3) (hx : x≠0) (i : Fin 3) :
    partialDeriv i (norm : R3→ℝ) x = ‖x‖⁻¹*x i := by
  unfold partialDeriv
  rw [(continuumNorm_hasFDerivAt x hx).fderiv]
  simp [EuclideanSpace.inner_single_right]

end MolecularGround
