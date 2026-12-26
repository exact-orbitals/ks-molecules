module
public import MolecularGround.Analysis.ContinuumSheetExponentialEnvelope
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumSheetExp_memLp (b : ℝ) (hb : 0 < b) :
    MemLp (fun x : R3=>Real.exp (-b*‖x‖)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
  apply (continuumIntegrableExpNorm (2*b) (by positivity)).congr
  exact Eventually.of_forall fun x=>by
    change Real.exp (-(2*b)*‖x‖)=‖Real.exp (-b*‖x‖)‖^2
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),pow_two,←Real.exp_add]
    congr 1
    ring

theorem continuumSheetWeightedPairing_integrable (f : ContinuumL2) (κ : ℝ) (hκ : 0 < κ)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume) :
    Integrable (fun x : R3=>Real.exp (κ*‖x‖/2)*‖f x‖) volume := by
  have hF : MemLp (fun x : R3=>Real.exp (κ*‖x‖)*‖f x‖) 2 volume := by
    apply (memLp_congr_ae (Eventually.of_forall fun x=>?_)).1 hf.norm
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h : MemLp (fun x : R3=>Real.exp (κ*‖x‖)*‖f x‖*Real.exp (-(κ/2)*‖x‖)) 1 volume :=
    hF.mul (continuumSheetExp_memLp (κ/2) (by positivity))
  have hI := memLp_one_iff_integrable.mp h
  apply hI.congr
  exact Eventually.of_forall fun x=>by
    change Real.exp (κ*‖x‖)*‖f x‖*Real.exp (-(κ/2)*‖x‖)=_
    rw [mul_comm (Real.exp (κ*‖x‖)*‖f x‖),←mul_assoc,←Real.exp_add]
    congr 2
    ring

theorem continuumSheetTailIntegral_tendsto (L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (F : R3→ℝ) (hF : Integrable F volume) (hFp : ∀ x,0≤F x) :
    Tendsto (fun n=>∫ x in {x : R3 | L n ≤ ‖x‖},F x) atTop (𝓝 0) := by
  let G := fun n : ℕ=>( {x : R3 | L n ≤ ‖x‖}).indicator F
  have hG (n : ℕ) : MeasurableSet {x : R3 | L n ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have h := tendsto_integral_of_dominated_convergence F
    (fun n=>(hF.indicator (hG n)).aestronglyMeasurable) hF
    (fun n=>Eventually.of_forall fun x=>by
      by_cases hx : L n ≤ ‖x‖
      · rw [indicator_of_mem hx,Real.norm_of_nonneg (hFp x)]
      · rw [indicator_of_notMem hx,norm_zero]
        exact hFp x)
    (f:=fun _=>0)
    (Eventually.of_forall fun x=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [hL.eventually (eventually_gt_atTop ‖x‖)] with n hn
      rw [indicator_of_notMem (not_le_of_gt hn)])
  simpa [G,integral_indicator,hG] using h

end MolecularGround
