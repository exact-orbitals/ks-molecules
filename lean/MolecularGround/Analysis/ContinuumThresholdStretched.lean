module
public import MolecularGround.Analysis.ContinuumFirstContourThreshold
public import MolecularGround.Analysis.ContinuumStretchedWeight
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumThresholdWeight_stretched (L ε M : ℝ) (hL : 1 ≤ L) (hε : 0 < ε)
    (hM : 0 ≤ M) (hMd : ∀ r,|deriv Real.smoothTransition r| ≤ M) :
    ∃ a : ℝ,0 < a ∧ ContinuumThresholdWeight L ε (continuumStretchedLogWeight L a) := by
  let a := ε/(2*M+1/2)
  have ha : 0 < a := by unfold a;positivity
  let ν := continuumStretchedLogWeight L a
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hSmooth := continuumStretchedLogWeight_contDiff (a:=a) hLp
  have hFlat (r : ℝ) (hr : r ≤ L) : ν r=0 := continuumStretchedLogWeight_flat hLp hr
  have hFlatD (r : ℝ) (hr : r ≤ L) : deriv ν r=0 := continuumDeriv_flat_left ν hSmooth L 0 r hFlat hr
  have hDer (r : ℝ) (hr : r ≥ L) : |deriv ν r| * Real.sqrt r ≤ ε := by
    calc
      _ ≤ a*(2*M+1/2) := continuumStretchedLogWeight_deriv_bound hLp ha.le hM hMd hr
      _ = _ := by unfold a;field_simp
  refine ⟨a,ha,hSmooth,fun r hr=>hFlat r hr.le,fun r hr=>hFlatD r hr.le,
    continuumStretchedLogWeight_nonneg L a ha.le,?_,hDer⟩
  intro r
  by_cases hr : r ≤ L
  · rw [hFlatD r hr,abs_zero]
    exact hε.le
  · have hR : L ≤ r := le_of_not_ge hr
    have hsqrt : 1 ≤ Real.sqrt r := by rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt (hL.trans hR)
    exact (le_mul_of_one_le_right (abs_nonneg _) hsqrt).trans (hDer r hR)

theorem continuumWeightedSourceRight_unweighted_le (ν : ℝ→ℝ) (hνp : ∀ r,0 ≤ ν r) (s : R3→ℂ)
    (hS : MemLp (continuumWeightedSourceRight ν s) 2 volume) (hs : AEStronglyMeasurable (continuumRadiusMass s) volume) :
    ∃ hS₀ : MemLp (continuumRadiusMass s) 2 volume, ‖hS₀.toLp _‖ ≤ ‖hS.toLp _‖ := by
  have hp (x : R3) : ‖continuumRadiusMass s x‖ ≤ ‖continuumWeightedSourceRight ν s x‖ := by
    unfold continuumRadiusMass continuumWeightedSourceRight
    have h := Real.one_le_exp_iff.mpr (hνp ‖x‖)
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (Real.sqrt_nonneg ‖x‖) (norm_nonneg (s x)))]
  let hS₀ := hS.mono' hs (Eventually.of_forall fun x=>by
    have h := hp x
    have hnon : 0 ≤ continuumWeightedSourceRight ν s x := by unfold continuumWeightedSourceRight;positivity
    rw [Real.norm_of_nonneg hnon] at h
    exact h)
  refine ⟨hS₀,?_⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply ENNReal.toReal_mono hS.eLpNorm_ne_top
  exact eLpNorm_mono_ae hS₀.aestronglyMeasurable (Eventually.of_forall hp)

end MolecularGround
