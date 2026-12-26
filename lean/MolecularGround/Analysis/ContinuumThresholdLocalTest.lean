module

public import MolecularGround.Analysis.ContinuumThresholdEnergyAlgebra
public import MolecularGround.Analysis.ContinuumThresholdPairing

open MeasureTheory Filter Set Metric
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- A compact test of an unknown local L² field that exactly cancels q′.
Its pairing with the violating sequence is the local L² cross product. -/
def continuumThresholdLocalTest (u : R3 → ℂ) (θ τ : ℝ → ℝ) (r : ℝ) : R3 → ℂ :=
  (ball (0:R3) r).indicator (fun x => star (u x)/(continuumContourQP (θ ‖x‖) (τ ‖x‖)))

theorem continuumThresholdLocalTest_memLp (u : R3 → ℂ) (θ τ : ℝ → ℝ)
    (hθ : Measurable θ) (hτ : Measurable τ) (r : ℝ)
    (hu : MemLp u 2 (volume.restrict (ball 0 r))) :
    MemLp (continuumThresholdLocalTest u θ τ r) 2 volume := by
  let K := ball (0:R3) r
  let q := fun x : R3 => continuumContourQP (θ ‖x‖) (τ ‖x‖)
  have hq : Measurable q := by unfold q continuumContourQP;fun_prop
  have hqm (x : R3) : 1≤‖q x‖ := (continuumContourQP_norm _ _).1
  have hu' : MemLp (fun x=>star (u x)) 2 (volume.restrict K) := hu.star
  have hM : AEStronglyMeasurable (fun x=>star (u x)/q x) (volume.restrict K) := by
    have hqi : AEStronglyMeasurable (fun x=> (q x)⁻¹) (volume.restrict K) := hq.inv.aestronglyMeasurable
    have hh : AEStronglyMeasurable (fun x=>star (u x)*(q x)⁻¹) (volume.restrict K) := hu'.aestronglyMeasurable.mul hqi
    simpa only [div_eq_mul_inv] using hh
  have hI : MemLp (fun x => star (u x)/q x) 2 (volume.restrict K) := by
    apply hu'.of_le_mul (c:=1) hM
    filter_upwards [] with x
    change ‖star (u x)/q x‖≤1*‖star (u x)‖
    rw [norm_div,one_mul]
    exact div_le_self (norm_nonneg _) (hqm x)
  exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hI

theorem continuumThresholdLocalTest_pairing (f u : R3 → ℂ) (θ τ : ℝ → ℝ) (r : ℝ) :
    continuumBilinearIntegral f (fun x => continuumContourQP (θ ‖x‖) (τ ‖x‖)) (continuumThresholdLocalTest u θ τ r)=
      ∫ x in ball (0:R3) r,star (u x)*f x := by
  unfold continuumBilinearIntegral continuumThresholdLocalTest
  rw [←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x∈ball (0:R3) r
  · simp only [Set.indicator_of_mem hx]
    have hq : continuumContourQP (θ ‖x‖) (τ ‖x‖)≠0 := norm_ne_zero_iff.1 (by linarith [(continuumContourQP_norm (θ ‖x‖) (τ ‖x‖)).1])
    field_simp [hq]
  · simp [Set.indicator_of_notMem hx]

/-- Quantitative local dual test norm, where q′ has modulus at least one. -/
theorem continuumThresholdLocalTest_norm (u : R3 → ℂ) (θ τ : ℝ → ℝ)
    (hθ : Measurable θ) (hτ : Measurable τ) (r : ℝ)
    (hu : MemLp u 2 (volume.restrict (ball 0 r))) :
    ‖(continuumThresholdLocalTest_memLp u θ τ hθ hτ r hu).toLp _‖≤
      Real.sqrt (∫ x in ball (0:R3) r,‖u x‖^2) := by
  let hg := continuumThresholdLocalTest_memLp u θ τ hθ hτ r hu
  have hS : ‖hg.toLp _‖^2≤∫ x in ball (0:R3) r,‖u x‖^2 := by
    rw [Lp.norm_toLp,toReal_eLpNorm_sq hg]
    rw [←integral_indicator measurableSet_ball]
    have hI : IntegrableOn (fun x=>‖u x‖^2) (ball (0:R3) r) := hu.integrable_norm_pow two_ne_zero
    apply integral_mono_ae (hg.integrable_norm_pow two_ne_zero) (hI.integrable_indicator measurableSet_ball)
    filter_upwards [] with x
    unfold continuumThresholdLocalTest
    by_cases hx : x∈ball (0:R3) r
    · simp only [Set.indicator_of_mem hx,norm_div,norm_star]
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _))
        (div_le_self (norm_nonneg _) (continuumContourQP_norm (θ ‖x‖) (τ ‖x‖)).1) 2
    · simp [Set.indicator_of_notMem hx]
  exact Real.le_sqrt_of_sq_le hS

/-- Exact modulus of the dual pairing is the local mass square. -/
theorem continuumThresholdLocalTest_massSq (v : R3 → ℂ) (θ τ : ℝ → ℝ) (r : ℝ)
    (hv : MemLp v 2 (volume.restrict (ball 0 r))) :
    ‖continuumBilinearIntegral v (fun x => continuumContourQP (θ ‖x‖) (τ ‖x‖)) (continuumThresholdLocalTest v θ τ r)‖=
      (Real.sqrt (∫ x in ball (0:R3) r,‖v x‖^2))^2 := by
  rw [continuumThresholdLocalTest_pairing]
  have hEq : (∫ x in ball (0:R3) r,star (v x)*v x)=Complex.ofReal (∫ x in ball (0:R3) r,‖v x‖^2) := by
    change (∫ x in ball (0:R3) r,star (v x)*v x)=Complex.ofRealCLM (∫ x in ball (0:R3) r,‖v x‖^2)
    rw [←Complex.ofRealCLM.integral_comp_comm (hv.integrable_norm_pow two_ne_zero)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [←continuumComplex_inner_eq_star,inner_self_eq_norm_sq_to_K]
    simp [Complex.ofRealCLM_apply,Complex.ofReal_pow]
  rw [hEq,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _=>sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]

end MolecularGround
