module
public import MolecularGround.Analysis.ContinuumMomentCircleBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
open MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMoment_absRpow_integrable (a b p : ℝ) (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => |t|^p) volume a b := by
  let M := max |a| |b|
  have hM : 0 ≤ M := (abs_nonneg a).trans (le_max_left _ _)
  have hPos : IntervalIntegrable (fun t : ℝ => |t|^p) volume 0 M := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM]
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM).mp (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=M) hp)).congr_fun _ measurableSet_Ioc
    intro t ht
    simp only [abs_of_nonneg ht.1.le]
  have hNeg : IntervalIntegrable (fun t : ℝ => |t|^p) volume (-M) 0 := by
    have h : IntervalIntegrable (fun t : ℝ => |-1*t|^p) volume (0/(-1:ℝ)) (M/(-1:ℝ)) :=
      hPos.comp_mul_left (c:= -1)
    simp only [div_neg,div_one,neg_one_mul,abs_neg] at h
    simpa only [neg_zero] using h.symm
  have hBoth := hNeg.trans hPos
  have ha : a ∈ Icc (-M) M := by
    have h := le_max_left |a| |b|
    exact ⟨by linarith [neg_le_abs a], (le_abs_self a).trans h⟩
  have hb : b ∈ Icc (-M) M := by
    have h := le_max_right |a| |b|
    exact ⟨by linarith [neg_le_abs b],(le_abs_self b).trans h⟩
  rw [intervalIntegrable_iff] at hBoth ⊢
  apply hBoth.mono_set
  intro t ht
  rw [uIoc_of_le (show -M≤M by linarith)]
  rcases le_total a b with hab|hba
  · rw [uIoc_of_le hab] at ht
    exact ⟨ha.1.trans_lt ht.1,ht.2.trans hb.2⟩
  · rw [uIoc_of_ge hba] at ht
    exact ⟨hb.1.trans_lt ht.1,ht.2.trans ha.2⟩

theorem continuumMoment_shiftedAbsRpow_integrable (a b s p : ℝ) (hp : -1<p) :
    IntervalIntegrable (fun t : ℝ => |t-s|^p) volume a b := by
  have h := (continuumMoment_absRpow_integrable (a-s) (b-s) p hp).comp_sub_right s
  simpa only [sub_add_cancel] using h

theorem continuumMoment_scaledAbsRpow_integrable (a b c p : ℝ) (hc : 0<c) (hp : -1<p) :
    IntervalIntegrable (fun t : ℝ => (c*|t|)^p) volume a b := by
  have h := (continuumMoment_absRpow_integrable a b p hp).const_mul (c^p)
  convert h using 1
  ext t
  exact Real.mul_rpow hc.le (abs_nonneg _)

end MolecularGround
