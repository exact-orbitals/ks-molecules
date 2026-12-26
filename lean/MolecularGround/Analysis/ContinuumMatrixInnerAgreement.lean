module
public import MolecularGround.Analysis.ContinuumMatrixTestDensity
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMatrixInnerAgreement (u₀ u₁ : ContinuumL2) (R : ℝ)
    (hEq : ∀ f : ContinuumL2,(∀ᵐ x ∂volume,R<‖x‖→f x=0) →
      continuumMatrixBilinear f u₀=continuumMatrixBilinear f u₁) :
    ∀ᵐ x : R3,‖x‖≤R→u₀ x=u₁ x := by
  let u := u₀-u₁
  let g : R3→ℂ := (closedBall 0 R).indicator (fun x=>star (u x))
  have hg : MemLp g 2 volume := by
    have h : MemLp (fun x=>star (u x)) 2 volume := by
      apply (Lp.memLp u).norm.mono' ((Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable)
      exact Eventually.of_forall fun x=>by simp
    exact h.indicator measurableSet_closedBall.nullMeasurableSet
  let f := hg.toLp g
  have hf : ∀ᵐ x ∂volume,R<‖x‖→f x=0 := by
    filter_upwards [hg.coeFn_toLp] with x hx hr
    rw [hx]
    unfold g
    exact indicator_of_notMem (by simpa [mem_closedBall,dist_zero_right] using hr.not_ge) _
  have hzero : continuumMatrixBilinear f u=0 := by
    unfold u
    rw [map_sub,hEq f hf,sub_self]
  rw [continuumMatrixBilinear_apply] at hzero
  have he : (fun x=>f x*u x)=ᵐ[volume] (closedBall 0 R).indicator (fun x=>((‖u x‖^2:ℝ):ℂ)) := by
    filter_upwards [hg.coeFn_toLp] with x hx
    change f x=g x at hx
    rw [hx]
    unfold g
    by_cases hr : x∈closedBall (0:R3) R
    · rw [indicator_of_mem hr,indicator_of_mem hr,mul_comm,←Complex.normSq_eq_norm_sq]
      exact Complex.mul_conj _
    · rw [indicator_of_notMem hr,indicator_of_notMem hr,zero_mul]
  rw [integral_congr_ae he,integral_indicator measurableSet_closedBall] at hzero
  have hInt : Integrable (fun x : R3=>‖u x‖^2) (volume.restrict (closedBall 0 R)) := ((Lp.memLp u).integrable_norm_pow two_ne_zero).integrableOn
  change (∫ x in closedBall (0:R3) R,Complex.ofRealCLM (‖u x‖^2))=0 at hzero
  rw [Complex.ofRealCLM.integral_comp_comm hInt] at hzero
  have hZ : ∫ x,(closedBall (0:R3) R).indicator (fun x=>‖u x‖^2) x=0 := by
    rw [integral_indicator measurableSet_closedBall]
    simpa using hzero
  have hNonneg : 0≤ᵐ[(volume:Measure R3)] (closedBall (0:R3) R).indicator (fun x=>‖u x‖^2) :=
    Eventually.of_forall fun x=>indicator_nonneg (fun _ _=>sq_nonneg _) _
  have hI : Integrable ((closedBall (0:R3) R).indicator (fun x=>‖u x‖^2)) :=
    ((Lp.memLp u).integrable_norm_pow two_ne_zero).indicator measurableSet_closedBall
  have hAE := (integral_eq_zero_iff_of_nonneg_ae hNonneg hI).mp hZ
  filter_upwards [hAE,Lp.coeFn_sub u₀ u₁] with x hx hsub hr
  have hr' : x∈closedBall (0:R3) R := by simpa [mem_closedBall,dist_zero_right] using hr
  rw [indicator_of_mem hr'] at hx
  change ‖u x‖^2=0 at hx
  have h0 : u x=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u x)] : ‖u x‖=0)
  change u x=u₀ x-u₁ x at hsub
  rw [h0] at hsub
  exact sub_eq_zero.mp hsub.symm

end MolecularGround
