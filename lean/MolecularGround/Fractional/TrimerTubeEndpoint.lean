module

public import MolecularGround.Fractional.TrimerTubeInitial
public import MolecularGround.Fractional.TrimerSixTrials

/-! Endpoint bounds from the physical heat pairing. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube

variable {t T R : ℝ} {x : X}

lemma wave_majorant (P : Path x R T) (ht : 0 < t) (z : X) :
    (√t)^9 * wave x R P.center t (x + √t • z) ≤ kernel z := by
  have hp : 0 < √t := Real.sqrt_pos.mpr ht
  have he : (√t)^9 * free x t (x + √t • z) = kernel z * Real.exp (-(151/100*t)) := by
    unfold free profile kernel
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le,mul_pow,Real.sq_sqrt ht.le,
      ← Real.exp_log (pow_pos hp 9),Real.log_pow,Real.log_sqrt ht.le,← Real.exp_add,← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  unfold wave
  rw [← mul_assoc,he]
  have hk : 0 ≤ kernel z := (Real.exp_pos _).le
  refine (mul_le_of_le_one_right (mul_nonneg hk (Real.exp_pos _).le) ?_).trans
    (mul_le_of_le_one_right hk (Real.exp_le_one_iff.mpr (by linarith)))
  unfold cut window expNegInvGlue
  split
  · exact zero_le_one
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))

lemma test_pair (P : Path x R T) (u : HeatSpace) :
    (⟪P.test t,u⟫_ℂ).re = ∫ y, wave x R P.center t y * (u y).re := by
  rw [HeatResolvent.re_pair (F := P.test t) (U := u) (P.test_ae t) .rfl]
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp [real_inner_eq_re_inner ℂ,RCLike.inner_apply,mul_comm])

lemma average_upper (u : HeatSpace) (hu : ∀ᵐ y, 0 ≤ (u y).re) (ht : 0 < t) :
    ∀ᵐ x, ∀ R T, ∀ P : Path x R T, (⟪P.test t,u⟫_ℂ).re ≤ (average (√t) u x).re := by
  let J := fun z : X => √t • z
  have hj : Measurable J := by unfold J; fun_prop
  have h := (integrable_shear hj kernel_int (Lp.memLp u)).1
  have hm := aestronglyMeasurable_shear hj (Lp.memLp u).aestronglyMeasurable
  filter_upwards [h.prod_left_ae,hm.prodMk_right,average_ae (√t) u] with x hx hx' he R T P
  obtain ⟨hi,_⟩ := sq_norm_integral_smul_le kernel_int hx' hx
  have hv := integral_re hi
  simp only [RCLike.re_to_complex,Complex.real_smul,Complex.re_ofReal_mul] at hv
  rw [test_pair,he]
  unfold translationAverage
  simp only [Complex.real_smul]
  unfold J at hv
  rw [← hv]
  let g := fun y => wave x R P.center t y * (u y).re
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure X)
    (fun y => g (x+y)) (√t) (hR := Real.sqrt_nonneg _)
  rw [integral_add_left_eq_self,show Module.finrank ℝ X = 9 by simp [X,Config],
    smul_eq_mul,eq_comm] at hs
  replace hs := congrArg (fun a => (√t)^9 * a) hs
  rw [mul_inv_cancel_left₀ (by positivity : (√t)^9 ≠ 0)] at hs
  change (∫ y, g y) ≤ _
  rw [hs,← integral_const_mul]
  have hu' := (Measure.quasiMeasurePreserving_smul (volume : Measure X)
    (Real.sqrt_pos.mpr ht).ne').ae ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae hu)
  have hn : ∀ᵐ z, (√t)^9 * g (x + √t • z) ≤ kernel z * (u (x + √t • z)).re := by
    filter_upwards [hu'] with z hz
    unfold g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (wave_majorant P ht z) hz
  refine integral_mono_of_nonneg ?_ ?_ hn
  · filter_upwards [hu'] with z hz
    change 0 ≤ (√t)^9 * (wave x R P.center t (x+√t • z) * (u (x+√t • z)).re)
    exact mul_nonneg (by positivity) (mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)) hz)
  · simpa only [J,RCLike.re_to_complex,Complex.real_smul,Complex.re_ofReal_mul] using hi.re

variable {mol : Molecule} {E : ℝ} (H : HeatResolvent mol)

/-- Almost every starting point works simultaneously for all smooth tubes
based there. No measurability of the family of paths is required. -/
theorem from_point (hE : -301/200 ≤ E) {f : HeatSpace} (hT : 0 < T)
    (hpos : ∀ s ∈ Set.Ioo (0:ℝ) T, ∀ᵐ y, 0 ≤ (H.evolution E s f y).re) :
    ∀ᵐ x, ∀ R, ∀ P : Path x R T, Smooth P →
      (⟪P.test T,f⟫_ℂ).re ≤ mass * (H.evolution E T f x).re := by
  let t := fun n : ℕ => T/((n:ℝ)+2)
  have ht (n) : t n ∈ Set.Ioo (0:ℝ) T := by
    unfold t
    exact ⟨by positivity,div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let u := fun n => H.evolution E (T-t n) f
  have hu : Tendsto u atTop (𝓝 (H.evolution E T f)) := by
    apply ((H.evolution_continuous E f) T hT.le).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht0.const_sub T,
      Eventually.of_forall fun n => (sub_pos.mpr (ht n).2).le⟩
  have hl := average_lim (r := fun n => √(t n)) (by simpa using ht0.sqrt) hu
  obtain ⟨s,-,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hb (n) := average_upper (u n) (hpos _ ⟨sub_pos.mpr (ht n).2,
    sub_lt_self _ (ht n).1⟩) (ht n).1
  filter_upwards [hs,ae_all_iff.mpr hb,Lp.coeFn_smul mass (H.evolution E T f)]
    with x hx hx' hm R P hp
  rw [Pi.smul_apply,Complex.real_smul] at hm
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp hx
  rw [hm,Complex.re_ofReal_mul] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
    (backward_comparison H hp hE hpos ⟨(ht (s n)).1,(ht (s n)).2.le⟩).trans
      (hx' (s n) R T P))

end MolecularGround.Fractional.Trimer.Tube
