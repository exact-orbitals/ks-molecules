module
public import MolecularGround.Analysis.ScalarPolarMeasure
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The radial measure of the interval `[1, 2)` is positive. -/
lemma scalar_annulus_factor_pos (k : ℕ) :
    0 < ∫ r : ScalarRadius, (if (1:ℝ) ≤ (r:ℝ) ∧ (r:ℝ)<2 then 1 else 0 : ℝ)
      ∂Measure.volumeIoiPow k := by
  let a : ScalarRadius := ⟨1,by simp⟩
  let b : ScalarRadius := ⟨2,by norm_num⟩
  let S : Set ScalarRadius := Iio b \ Iio a
  have hS : MeasurableSet S := measurableSet_Iio.diff measurableSet_Iio
  have he : (fun r : ScalarRadius=>(if (1:ℝ) ≤ (r:ℝ) ∧ (r:ℝ)<2 then 1 else 0 : ℝ)) =
      S.indicator (fun _=>1) := by
    funext r
    change (if (1:ℝ) ≤ (r:ℝ) ∧ (r:ℝ)<2 then 1 else 0 : ℝ) = _
    simp [S,a,b,Set.indicator,← Subtype.coe_le_coe,← Subtype.coe_lt_coe]
  rw [he,integral_indicator hS,integral_const]
  have hsub : Iio a ⊆ Iio b := fun r hr=>lt_trans hr (show a < b by norm_num [a,b,← Subtype.coe_lt_coe])
  have ha : Measure.volumeIoiPow k (Iio a) < ⊤ := by rw [Measure.volumeIoiPow_apply_Iio]; exact ENNReal.ofReal_lt_top
  have hb : Measure.volumeIoiPow k (Iio b) < ⊤ := by rw [Measure.volumeIoiPow_apply_Iio]; exact ENNReal.ofReal_lt_top
  have hlt : Measure.volumeIoiPow k (Iio a) < Measure.volumeIoiPow k (Iio b) := by
    rw [Measure.volumeIoiPow_apply_Iio,Measure.volumeIoiPow_apply_Iio]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    dsimp [a,b]
    apply div_lt_div_of_pos_right _ (by positivity)
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  have hn : Measure.volumeIoiPow k S ≠ ∞ := ne_of_lt ((measure_mono sdiff_subset).trans_lt hb)
  have hpos : 0 < Measure.volumeIoiPow k S := by
    rw [show S=Iio b\Iio a from rfl,measure_sdiff hsub measurableSet_Iio.nullMeasurableSet ha.ne]
    exact tsub_pos_of_lt hlt
  simpa only [smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ] using ENNReal.toReal_pos hpos.ne' hn

end MolecularGround

namespace MolecularGround
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {H : Type*} [NormedAddCommGroup H]
local notation "E" => EuclideanSpace ℝ ι

end MolecularGround
