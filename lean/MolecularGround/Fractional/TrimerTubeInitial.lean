module

public import MolecularGround.Fractional.TrimerTubeComparison
public import MolecularGround.Analysis.Translations
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Strong initial limit of the free Gaussian majorant. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube

def kernel (z : X) := Real.exp (-(1/2:ℝ) * ‖z‖^2)
def mass := ∫ z, kernel z

lemma kernel_int : Integrable kernel := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (1/2:ℂ)) (by norm_num) 0 (0 : X)).norm
  unfold kernel
  simpa [Complex.norm_exp,← Complex.ofReal_pow] using h

lemma mass_pos : 0 < mass := by
  apply (integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos _).le) kernel_int).mpr
  change 0 < volume (Function.support kernel)
  rw [show Function.support kernel = Set.univ from
    Set.eq_univ_of_forall (fun y => (Real.exp_pos _).ne')]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

def shift (w : X) : C(X,X) := ⟨fun y => y + w, continuous_id.add continuous_const⟩
lemma shift_mp (w : X) : MeasurePreserving (shift w) := measurePreserving_add_right volume w

def moved (w : X) (u : HeatSpace) : HeatSpace := Lp.compMeasurePreserving _ (shift_mp w) u

lemma moved_lim {w : ℕ → X} {u : ℕ → HeatSpace} {f : HeatSpace}
    (hw : Tendsto w atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 f)) :
    Tendsto (fun n => moved (w n) (u n)) atTop (𝓝 f) := by
  have hc : Continuous shift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  have h := hu.compMeasurePreservingLp ((hc.tendsto _).comp hw) (fun n => shift_mp (w n))
    (shift_mp 0) (by simp)
  have he : moved 0 f = f := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving f (shift_mp 0)).trans ?_
    exact ae_of_all _ fun y => congrArg f (add_zero y)
  exact he ▸ (show Tendsto (fun n => moved (w n) (u n)) atTop (𝓝 (moved 0 f)) from h)

lemma moved_diff (w : X) (u f : HeatSpace) :
    (∫ x, ‖u (x+w) - f x‖^2) = ‖moved w u - f‖^2 := by
  have he : moved w u - f =ᵐ[volume] fun x => u (x+w) - f x := by
    filter_upwards [Lp.coeFn_sub (moved w u) f,Lp.coeFn_compMeasurePreserving u (shift_mp w)]
      with x hx hy
    exact hx.trans (congrArg (· - f x) hy)
  rw [← real_inner_self_eq_norm_sq,inner_eq_integral_of_ae he he]
  simp only [real_inner_self_eq_norm_sq]

def average (r : ℝ) (u : HeatSpace) : HeatSpace :=
  (memLp_translationAverage (J := fun z => r • z) (by fun_prop)
    kernel_int (Lp.memLp u)).1.toLp _

lemma average_ae (r : ℝ) (u : HeatSpace) :
    average r u =ᵐ[volume] translationAverage kernel (fun z => r • z) u :=
  (memLp_translationAverage (J := fun z => r • z) (by fun_prop)
    kernel_int (Lp.memLp u)).1.coeFn_toLp

lemma average_bound (r : ℝ) (u f : HeatSpace) :
    ‖average r u - mass • f‖^2 ≤
      mass * ∫ z, kernel z * ‖moved (r • z) u - f‖^2 := by
  let J := fun z : X => r • z
  have hj : Measurable J := by unfold J; fun_prop
  have h := (integrable_shear hj kernel_int (Lp.memLp u)).1
  have h' := (integrable_shear (J := fun _ : X => 0) measurable_const kernel_int (Lp.memLp f)).1
  have hm := (aestronglyMeasurable_shear hj (Lp.memLp u).aestronglyMeasurable).sub
    (Lp.memLp f).aestronglyMeasurable.comp_snd
  have hd : Integrable (fun p : X × X => |kernel p.1| * ‖u (p.2+J p.1)-f p.2‖^2)
      (volume.prod volume) := by
    refine ((h.add h').const_mul 2).mono' (kernel_int.abs.aestronglyMeasurable.comp_fst.mul
      (hm.norm.pow 2)) (ae_of_all _ fun p => ?_)
    simp only [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),Pi.add_apply,
      add_zero,← mul_add,mul_left_comm (2:ℝ) |kernel p.1|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have he := norm_sub_le (u (p.2+J p.1)) (f p.2)
    nlinarith [sq_nonneg (‖u (p.2+J p.1)‖-‖f p.2‖),norm_nonneg (u (p.2+J p.1)-f p.2)]
  have hk (z) : |kernel z| = kernel z := abs_of_pos (Real.exp_pos _)
  have hl := (Lp.memLp (average r u-mass • f)).integrable_norm_pow two_ne_zero
  have hh := integral_mono_ae hl (hd.integral_prod_right.const_mul mass) ?_
  · rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rw [integral_const_mul,← integral_prod_symm _ hd,integral_prod _ hd] at hh
    simpa only [hk,integral_const_mul,moved_diff,J] using hh
  filter_upwards [hd.prod_left_ae,hm.prodMk_right,average_ae r u,
    Lp.coeFn_sub (average r u) (mass • f),Lp.coeFn_smul mass f] with x h1 h2 h3 h4 h5
  obtain ⟨hi,he⟩ := sq_norm_integral_smul_le kernel_int h2 h1
  have hj' : Integrable (fun z => kernel z • f x) := kernel_int.smul_const _
  have ha : Integrable (fun z => kernel z • u (x+J z)) := by
    refine (hi.add hj').congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply,Pi.sub_apply,smul_sub,sub_add_cancel]
  rw [h4,Pi.sub_apply,h5,Pi.smul_apply,h3]
  simp only [Pi.sub_apply,smul_sub] at he
  erw [integral_sub ha hj',integral_smul_const] at he
  simp only [hk,mass,J,translationAverage] at he ⊢
  exact he

lemma moved_cont (u : HeatSpace) : Continuous (fun w => moved w u) := by
  have hc : Continuous shift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  exact continuous_const.compMeasurePreservingLp hc shift_mp (by simp)

set_option maxHeartbeats 500000 in
lemma average_lim {r : ℕ → ℝ} {u : ℕ → HeatSpace} {f : HeatSpace}
    (hr : Tendsto r atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 f)) :
    Tendsto (fun n => average (r n) (u n)) atTop (𝓝 (mass • f)) := by
  obtain ⟨C,hC⟩ := hu.norm.isBoundedUnder_le
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun n z => kernel z * ‖moved (r n • z) (u n) - f‖^2) (f := fun _ => (0:ℝ))
    (l := atTop) (fun z => kernel z * (C+‖f‖)^2) ?_ ?_ (kernel_int.mul_const _) ?_
  · rw [integral_zero] at ht
    have h := squeeze_zero (fun n => sq_nonneg ‖average (r n) (u n)-mass • f‖)
      (fun n => average_bound _ _ _) (by simpa using ht.const_mul mass)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt
  · refine Eventually.of_forall fun n => ?_
    have hc : Continuous (fun z : X => moved (r n • z) (u n)) :=
      (moved_cont (u n)).comp (continuous_id.const_smul (r n))
    have hd : Continuous (fun z : X => ‖moved (r n • z) (u n) - f‖^2) := by fun_prop
    exact kernel_int.aestronglyMeasurable.mul hd.aestronglyMeasurable
  · filter_upwards [hC] with n hn
    refine ae_of_all _ fun z => ?_
    have hk : 0 ≤ kernel z := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg hk (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hk
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [moved,Lp.norm_compMeasurePreserving]
    exact hn
  · refine ae_of_all _ fun z => ?_
    have h := moved_lim (w := fun n => r n • z) (by simpa using hr.smul_const z) hu
    simpa using (((h.sub_const f).norm.pow 2).const_mul (kernel z))

end MolecularGround.Fractional.Trimer.Tube
