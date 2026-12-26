module
public import MolecularGround.Analysis.ContinuumWeightedMomentNormalized
public import MolecularGround.Analysis.ContinuumPolynomialWeight
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- The higher exterior moments have both polynomially weighted L²
integrability and the source integrability required by the threshold estimate. -/
theorem continuumMomentPhysicalTail_polynomial_memLp (θ : ℝ → ℝ) (hθ : Continuous θ)
    (R : ℝ) (hR : 1≤R) (m : ℕ) (hm : 3 ≤ m) (S : Set ContinuumSphere) (hS : MeasurableSet S) :
    MemLp (fun x=>(1+‖x‖^2) • continuumMomentPhysicalTail θ m R S x) 2 volume ∧
    MemLp (fun x=>(Real.sqrt ‖x‖*(1+‖x‖)) * ‖continuumMomentPhysicalTail θ m R S x‖) 2 volume := by
  let g := continuumMomentPhysicalTail θ m R S
  let g₀ := continuumMomentPhysicalTail θ (m-2) R S
  have hr : 0<R := zero_lt_one.trans_le hR
  have hg := continuumMomentPhysicalTail_memLp θ hθ m (by omega) R hr S hS
  have hg₀ := continuumMomentPhysicalTail_memLp θ hθ (m-2) (by omega) R hr S hS
  have hShift : g=ᵐ[volume] fun x=>if ‖x‖ ≤ R then 0 else g₀ x/(continuumMomentRay θ ‖x‖)^2 := by
    have h := continuumMomentPhysicalTail_shift_two θ (m-2) R S
    simpa [g,g₀,show m-2+2=m by omega] using h
  have hNorm : ∀ᵐ x, ‖(1+‖x‖^2) • g x‖ ≤ 2*‖g₀ x‖ := by
    filter_upwards [hShift] with x hx
    rw [hx,norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases hxR : ‖x‖ ≤ R
    · simp [hxR]
    · rw [ite_eq_right hxR,norm_div,norm_pow,continuumMomentRay_norm θ ‖x‖ (norm_nonneg _)]
      have hp : 1<‖x‖ := hR.trans_lt (lt_of_not_ge hxR)
      have hq : 0<‖x‖^2 := by positivity
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hq).2
      have hh : 1+‖x‖^2≤2*‖x‖^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (g₀ x))]
  have hP : MemLp (fun x=>(1+‖x‖^2) • g x) 2 volume := by
    exact hg₀.of_le_mul (c:=2) ((by fun_prop : Measurable (fun x : R3=>1+‖x‖^2)).aestronglyMeasurable.smul hg.aestronglyMeasurable) hNorm
  refine ⟨hP,?_⟩
  apply hP.of_le_mul (c:=2) ((by fun_prop : Measurable (fun x : R3=>Real.sqrt ‖x‖*(1+‖x‖))).aestronglyMeasurable.mul hg.aestronglyMeasurable.norm)
  filter_upwards [continuumMomentPhysicalTail_inner_zero_ae θ m R S] with x hx
  change ‖Real.sqrt ‖x‖*(1+‖x‖)*‖g x‖‖ ≤ 2*‖(1+‖x‖^2) • g x‖
  rw [Real.norm_of_nonneg (by positivity),norm_smul,Real.norm_of_nonneg (by positivity)]
  by_cases hxR : ‖x‖ ≤ R
  · have he : g x=0 := hx hxR
    simp [he]
  · have hp : 1<‖x‖ := hR.trans_lt (lt_of_not_ge hxR)
    have hs : Real.sqrt ‖x‖ ≤ ‖x‖ := by
      have hS₀ := Real.sqrt_nonneg ‖x‖
      have hS₁ := Real.sq_sqrt (norm_nonneg x)
      nlinarith
    have hh : Real.sqrt ‖x‖*(1+‖x‖) ≤ 2*(1+‖x‖^2) := by
      have h := mul_le_mul_of_nonneg_right hs (by positivity : 0≤1+‖x‖)
      nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (g x))]

theorem continuumInnerTest_polynomial_memLp (R : ℝ) (hR : 0≤R) (g : R3 → ℂ)
    (hg : MemLp g 2 volume) (hSupp : ∀ᵐ x, R<‖x‖ → g x=0) :
    MemLp (fun x=>(1+‖x‖^2) • g x) 2 volume ∧
    MemLp (fun x=>(Real.sqrt ‖x‖*(1+‖x‖)) * ‖g x‖) 2 volume := by
  constructor
  · apply hg.of_le_mul (c:=1+R^2) ((by fun_prop : Measurable (fun x : R3=>1+‖x‖^2)).aestronglyMeasurable.smul hg.aestronglyMeasurable)
    filter_upwards [hSupp] with x hx
    change ‖(1+‖x‖^2) • g x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases hr : R<‖x‖
    · simp [hx hr]
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [le_of_not_gt hr,norm_nonneg x]
  · apply hg.of_le_mul (c:=Real.sqrt R*(1+R)) ((by fun_prop : Measurable (fun x : R3=>Real.sqrt ‖x‖*(1+‖x‖))).aestronglyMeasurable.mul hg.aestronglyMeasurable.norm)
    filter_upwards [hSupp] with x hx
    change ‖Real.sqrt ‖x‖*(1+‖x‖)*‖g x‖‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hr : R<‖x‖
    · simp [hx hr]
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (Real.sqrt_le_sqrt (le_of_not_gt hr)) (by linarith [le_of_not_gt hr]) (by positivity) (Real.sqrt_nonneg _)

end MolecularGround
