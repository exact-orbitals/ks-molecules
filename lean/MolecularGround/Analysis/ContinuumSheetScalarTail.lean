module
public import MolecularGround.Analysis.ContinuumSheetWeightedPairing
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumSheetScalar_tail (f v : ContinuumL2) (κ M r₀ L : ℝ)
    (hκ : 0 < κ) (hM : 0 ≤ M) (hL : r₀ ≤ L)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume)
    (hOuter : ∀ᵐ x : R3,r₀ ≤ ‖x‖ → ‖v x‖ ≤ M*Real.exp (κ*‖x‖/2)) :
    ‖continuumMatrixBilinear f v-continuumMatrixBilinear f (continuumBallMultiplier L v)‖ ≤
      M*(∫ x in {x : R3 | L ≤ ‖x‖}, Real.exp (κ*‖x‖/2)*‖f x‖) := by
  let S := {x : R3 | L ≤ ‖x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  let F := fun x : R3=>f x*v x
  have hF : Integrable F := memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp v))
  have hF' : Integrable (fun x=>f x*(continuumBallMultiplier L v) x) :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp (continuumBallMultiplier L v)))
  have hW := continuumSheetWeightedPairing_integrable f κ hκ hf
  have hEq : continuumMatrixBilinear f v-continuumMatrixBilinear f (continuumBallMultiplier L v) =
      ∫ x,S.indicator F x := by
    rw [continuumMatrixBilinear_apply,continuumMatrixBilinear_apply,←integral_sub hF hF']
    apply integral_congr_ae
    filter_upwards [continuumBallMultiplier_value_ae L v] with x hx
    change f x*v x-f x*(continuumBallMultiplier L v) x=S.indicator F x
    rw [hx]
    by_cases h : ‖x‖<L
    · have hn : x∉S := not_le_of_gt h
      simp [h,indicator_of_notMem hn]
    · have hn : x∈S := le_of_not_gt h
      simp [h,indicator_of_mem hn,F]
  rw [hEq]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul,←integral_indicator hS]
  apply integral_mono_ae (hF.indicator hS).norm ((hW.const_mul M).indicator hS)
  filter_upwards [hOuter] with x hx
  by_cases hs : x∈S
  · rw [indicator_of_mem hs,indicator_of_mem hs,norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (hL.trans hs)) (norm_nonneg _)).trans (by ring_nf; exact le_rfl)
  · simp [indicator_of_notMem hs]

theorem continuumSheetScalar_bound (f v : ContinuumL2) (κ M I R₀ : ℝ)
    (hκ : 0 < κ) (hM : 0 ≤ M)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume)
    (hOuter : ∀ᵐ x : R3,R₀ ≤ ‖x‖ → ‖v x‖ ≤ M*Real.exp (κ*‖x‖/2))
    (hInner : ‖continuumBallMultiplier R₀ v‖ ≤ I) :
    ‖continuumMatrixBilinear f v‖ ≤
      ‖f‖*I + M*(∫ x,Real.exp (κ*‖x‖/2)*‖f x‖) := by
  let A := continuumMatrixBilinear f v
  let B := continuumMatrixBilinear f (continuumBallMultiplier R₀ v)
  have hB : ‖B‖ ≤ ‖f‖*I := (continuumMatrixIntegral_bound f (continuumBallMultiplier R₀ v)).trans
    (mul_le_mul_of_nonneg_left hInner (norm_nonneg _))
  have hT := continuumSheetScalar_tail f v κ M R₀ R₀ hκ hM le_rfl hf hOuter
  have hW := continuumSheetWeightedPairing_integrable f κ hκ hf
  have hI : (∫ x in {x : R3 | R₀≤‖x‖},Real.exp (κ*‖x‖/2)*‖f x‖) ≤ ∫ x,Real.exp (κ*‖x‖/2)*‖f x‖ := by
    rw [←integral_indicator (measurableSet_le measurable_const measurable_norm)]
    apply integral_mono_ae (hW.indicator (measurableSet_le measurable_const measurable_norm)) hW
    exact Eventually.of_forall fun x=>by
      by_cases hx : R₀≤‖x‖
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]; positivity
  calc
    ‖A‖ = ‖B+(A-B)‖ := by congr 1;abel
    _ ≤ ‖B‖+‖A-B‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hB (hT.trans (mul_le_mul_of_nonneg_left hI hM))

end MolecularGround
