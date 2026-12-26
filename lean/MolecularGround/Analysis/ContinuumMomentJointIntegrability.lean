module
public import MolecularGround.Analysis.ContinuumMomentAngularIntegral
open MeasureTheory Set Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentCircleNorm_tail_bound (r s a : ℝ) (hs : 0<s) (hr : 2*s≤r) :
    (∫ t in Ioc 0 (2*Real.pi),continuumMomentCircleNorm r s a t) ≤ 4*Real.pi/r := by
  have hrp : 0<r := by linarith
  have hne : r≠s := by linarith
  have h := continuumMomentCircleNorm_continuous r s a hrp.le hs hne
  have hI : (∫ t in Ioc 0 (2*Real.pi),continuumMomentCircleNorm r s a t) ≤ ∫ _t in Ioc 0 (2*Real.pi),(2:ℝ)/r := by
    apply integral_mono_ae h.integrableOn_Ioc (continuous_const.integrableOn_Ioc)
    filter_upwards with t
    have hg := continuumMomentCircle_radial_gap r s a t hrp.le hs.le
    rw [abs_of_nonneg (by linarith : 0≤r-s)] at hg
    have hrd : r/2≤r-s := by linarith
    have hh := hrd.trans hg
    unfold continuumMomentCircleNorm
    rw [circleMap_zero]
    calc
      _ ≤ (r/2)⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le (by linarith : 0<r/2) hh) (by linarith : 0<r/2)).2 hh
      _ = _ := by field_simp
  calc
    _ ≤ _ := hI
    _ = _ := by rw [setIntegral_const,Measure.real,Real.volume_Ioc];simp [ENNReal.toReal_ofReal Real.pi_pos.le];ring

theorem continuumMoment_nearWeight_integrable (R s T : ℝ) (hRT : R≤T) (w : ℝ → ℂ)
    (hw : MemLp w 2 (volume.restrict (Ioi R))) :
    IntegrableOn (fun r=>‖w r‖*|r-s|^(-1/4:ℝ)) (Ioc R T) := by
  have hw' : MemLp w 2 (volume.restrict (Ioc R T)) := hw.mono_measure (Measure.restrict_mono (show Ioc R T ⊆ Ioi R from fun _ h=>h.1) le_rfl)
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hRT).mp
    (continuumMoment_shiftedAbsRpow_integrable R T s (-1/2) (by norm_num))
  have h : Integrable (fun r=>‖w r‖^2+|r-s|^(-1/2:ℝ)) (volume.restrict (Ioc R T)) :=
    (hw'.integrable_norm_pow two_ne_zero).add hI
  apply (h.const_mul (1/2:ℝ)).mono' (hw'.norm.aestronglyMeasurable.mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le hRT).mp (continuumMoment_shiftedAbsRpow_integrable R T s (-1/4) (by norm_num))).aestronglyMeasurable)
  filter_upwards with r
  change ‖‖w r‖*|r-s|^(-1/4:ℝ)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
  have he : (|r-s|^(-1/4:ℝ))^2=|r-s|^(-1/2:ℝ) := by
    by_cases hrs : r=s
    · subst r; simp
    rw [pow_two,←Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hrs))]
    norm_num
  have hh := sq_nonneg (‖w r‖-|r-s|^(-1/4:ℝ))
  change _ ≤ (1/2:ℝ)*(‖w r‖^2+|r-s|^(-1/2:ℝ))
  rw [←he]
  nlinarith only [hh]

end MolecularGround
