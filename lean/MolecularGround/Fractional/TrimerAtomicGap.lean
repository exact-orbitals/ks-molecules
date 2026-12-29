module

public import MolecularGround.Fractional.TrimerAtomicPoincare

/-! A uniform one-center variational gap with one compact probe. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Hydrogen

variable {ε : ℝ} (z : R3) {f : R3 → ℝ}

def weight (ε : ℝ) (x : R3) := Real.exp (Real.sqrt (‖x-z‖^2 + ε))

lemma weight_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (weight z ε) := by
  have h : ContDiff ℝ ∞ (fun x : R3 => ‖x-z‖^2 + ε) :=
    (contDiff_normSq_sub (ℓ := ContinuousLinearMap.id ℝ R3)).add contDiff_const
  exact (h.sqrt (fun _ => by positivity)).exp

lemma weight_deriv (hε : 0 < ε) (i : Fin 3) (x : R3) :
    partialDeriv i (weight z ε) x = radialField z ε i x * weight z ε x := by
  have hd := hasFDerivAt_normSq_comp (ℓ := ContinuousLinearMap.id ℝ R3) (c := z) (x := x)
    (ψ := fun t => Real.sqrt (t + ε))
    (((hasDerivAt_id _).add_const ε).sqrt (by simp only [id_eq]; positivity))
  simp only [ContinuousLinearMap.id_apply] at hd
  unfold weight
  erw [partialDeriv_exp hd.differentiableAt,partialDeriv,hd.fderiv]
  simp [radialField,radialInv,EuclideanSpace.inner_single_right,div_eq_mul_inv]
  ring

lemma weight_bounds (hε : ε ≤ 1) (x : R3) (hx : x ∈ Metric.ball z 12) :
    1 ≤ weight z ε x ∧ weight z ε x ≤ Real.exp 13 := by
  rw [Metric.mem_ball,dist_eq_norm] at hx
  exact ⟨Real.one_le_exp (Real.sqrt_nonneg _), Real.exp_le_exp.mpr
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [norm_nonneg (x-z)]⟩)⟩

lemma weighted_gradient (hε : 0 < ε) (hε' : ε ≤ 1) (hf : IsTest f) :
    (∑ i, ∫ x in Metric.ball z 12, ‖partialDeriv i (fun y => weight z ε y * f y) x‖ ^ 2) ≤
      (Real.exp 13)^2 * ((∫ x, ∑ i, ‖partialDeriv i f x‖ ^ 2) + (∫ x, ‖f x‖ ^ 2) -
        2 * (∫ x, radialInv z ε x * ‖f x‖ ^ 2)) := by
  let G := radialField z ε
  let H (i : Fin 3) (x : R3) := G i x * ⟪partialDeriv i f x, f x⟫_ℝ
  have hG i : ContDiff ℝ ∞ (G i) := (radial_smooth z hε i).1
  have hdf i : Integrable (fun x => partialDeriv i (G i) x * ‖f x‖^2) :=
    hf.integrable_potential ((contDiff_partialDeriv (hG i) i).continuous.locallyIntegrable)
  have hH (i) : Integrable (H i) := by
    have h1 := (hG i).continuous.mul ((hf.partialDeriv i).smooth.continuous.mul hf.smooth.continuous)
    refine (h1.integrable_of_hasCompactSupport (hf.compact.mul_left.mul_left) :
        Integrable (fun x => G i x * (partialDeriv i f x * f x))).congr ?_
    exact ae_of_all _ fun x => by simp [H,mul_comm]
  have he (i) : (∫ x, partialDeriv i (G i) x * ‖f x‖^2) = -(2 * ∫ x, H i x) := by
    have hK : IsCompact (Metric.cthickening 1 (tsupport f)) := hf.compact.isCompact.cthickening
    obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (hG i).continuous.continuousOn
    obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn
      (contDiff_partialDeriv (hG i) i).continuous.continuousOn
    exact hf.hasH1Gradient.integral_partialDeriv_mul_sq (hG i) i (C := max a b)
      (fun x hx => ⟨(ha x hx).trans (le_max_left _ _), (hb x hx).trans (le_max_right _ _)⟩)
  have hri : Continuous (radialInv z ε) :=
    ((continuous_id.sub continuous_const).norm.pow 2 |>.add continuous_const).sqrt.inv₀
      (fun x => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)).ne')
  have hr := hf.integrable_potential hri.locallyIntegrable
  have hi := integrable_finsetSum Finset.univ fun i _ => hH i
  have hj := integrable_finsetSum Finset.univ fun i _ => hdf i
  have hb : 2 * (∫ x, radialInv z ε x * ‖f x‖ ^ 2) ≤ ∫ x, -(2 * ∑ i, H i x) := by
    calc
      _ ≤ ∫ x, ∑ i, partialDeriv i (G i) x * ‖f x‖^2 := by
        rw [← integral_const_mul]
        refine integral_mono (hr.const_mul _) hj fun x => ?_
        rw [← mul_assoc, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (radial_div z hε x) (sq_nonneg _)
      _ = ∫ x, -(2 * ∑ i, H i x) := by
        rw [integral_finsetSum _ (fun i _ => hdf i), integral_neg, integral_const_mul,
          integral_finsetSum _ (fun i _ => hH i)]
        simp_rw [he,Finset.sum_neg_distrib,Finset.mul_sum]
  have hk := integrable_finsetSum Finset.univ fun i _ => hf.integrable_partialDeriv_sq i
  have hm := hf.memLp.integrable_norm_pow two_ne_zero
  let F (x : R3) := ((∑ i, ‖partialDeriv i f x‖^2) + ‖f x‖^2) - -(2 * ∑ i, H i x)
  have hF : Integrable F := (hk.add hm).sub (hi.const_mul 2).neg
  have hp (x : R3) : (∑ i, (partialDeriv i f x + G i x * f x)^2) ≤ F x := by
    have h1 (i) : (partialDeriv i f x + G i x * f x)^2 =
        ‖partialDeriv i f x‖^2 + G i x ^ 2 * ‖f x‖^2 + 2 * H i x := by
      simp only [H,Real.inner_apply,Real.norm_eq_abs,sq_abs]
      ring
    simp only [h1,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,F,sub_neg_eq_add]
    exact add_le_add_left (add_le_add_right (mul_le_of_le_one_left (sq_nonneg _)
      (radial_sq_le z hε x)) _) _
  have hw : IsTest (fun y => weight z ε y * f y) :=
    ⟨(weight_smooth z hε).mul hf.smooth,hf.compact.mul_left⟩
  rw [← integral_finsetSum _ (fun i _ => (hw.integrable_partialDeriv_sq i).integrableOn)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (sq_nonneg _))
  erw [← integral_add hk hm, ← integral_sub (hk.add hm) (hi.const_mul 2).neg]
  change _ ≤ (Real.exp 13)^2 * ∫ x, F x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := Metric.ball z 12)
    hF (ae_of_all _ fun x => (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hp x))) (sq_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono_ae ((integrable_finsetSum Finset.univ fun i _ =>
    hw.integrable_partialDeriv_sq i).integrableOn) (hF.const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have he' (i) : ‖partialDeriv i (fun y => weight z ε y * f y) x‖ ^ 2 =
      (weight z ε x)^2 * (partialDeriv i f x + G i x * f x)^2 := by
    rw [partialDeriv_mul ((weight_smooth z hε).differentiable (by simp) x)
      (hf.smooth.differentiable (by simp) x), weight_deriv z hε,Real.norm_eq_abs,sq_abs]
    unfold G
    ring
  simp only [he',← Finset.mul_sum]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (weight_bounds z hε' x hx).1)
    (weight_bounds z hε' x hx).2 2) (hp x) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

def defect (f : R3 → ℝ) :=
  (∫ x, ∑ i, ‖partialDeriv i f x‖ ^ 2) + (∫ x, ‖f x‖ ^ 2) +
    2 * (∫ x, atomicPotential z x * ‖f x‖ ^ 2)

theorem tail_gap (hf : IsTest f) :
    (∫ x, ‖f x‖ ^ 2) ≤ 2 * defect z f + 16 * (∫ x in Metric.ball z 4, f x ^ 2) := by
  have hσ : IsRelative (ContinuousLinearMap.id ℝ R3) id := fun _ => rfl
  obtain ⟨h1,h2⟩ := hf.hasH1Gradient.hardy hσ z
  simp only [ContinuousLinearMap.id_apply,id_eq] at h1 h2
  let B := Metric.ball z 4
  have hm := hf.memLp.integrable_norm_pow two_ne_zero
  have hn : Integrable (fun x => f x ^ 2) := by simpa [Real.norm_eq_abs] using hm
  have h3 := h1.integrable_norm_pow two_ne_zero
  have hi := hf.integrable_potential (atomic_locallyIntegrable z)
  have h : -(∫ x, atomicPotential z x * ‖f x‖ ^ 2) ≤
      1/16 * (∫ x, ‖‖x-z‖⁻¹ • f x‖ ^ 2) + 1/4 * (∫ x, ‖f x‖ ^ 2) +
        4 * (∫ x in B, f x ^ 2) := by
    rw [← integral_neg,← integral_indicator measurableSet_ball,← integral_const_mul,
      ← integral_const_mul (1/4:ℝ),← integral_const_mul (4:ℝ)]
    erw [← integral_add (h3.const_mul _) (hm.const_mul _),
      ← integral_add ((h3.const_mul _).add (hm.const_mul _)) ((hn.indicator measurableSet_ball).const_mul _)]
    refine integral_mono hi.neg
      (((h3.const_mul _).add (hm.const_mul _)).add ((hn.indicator measurableSet_ball).const_mul _))
      (fun x => ?_)
    simp only [atomicPotential,one_div,dist_eq_norm,neg_mul,neg_neg,Pi.add_apply,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      nlinarith [sq_nonneg (‖x-z‖⁻¹ * f x - 8*f x), sq_nonneg (f x)]
    · rw [Set.indicator_of_notMem hx]
      have hh : ‖x-z‖⁻¹ ≤ 1/4 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by simpa [B,Metric.mem_ball,dist_eq_norm] using hx)
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (f x)),
        mul_nonneg (sq_nonneg ‖x-z‖⁻¹) (sq_nonneg (f x))]
  unfold defect
  rw [integral_finsetSum _ (fun i _ => hf.integrable_partialDeriv_sq i)]
  unfold B at h
  linarith [integral_nonneg (μ := volume) (fun x : R3 => sq_nonneg ‖‖x-z‖⁻¹ • f x‖)]

def probe := (Metric.ball z 4).indicator (weight z 0)

lemma probe_mem : MemLp (probe z) 2 volume := by
  have h : Continuous (weight z 0) :=
    ((continuous_id.sub continuous_const).norm.pow 2 |>.add continuous_const).sqrt.rexp
  exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
      (((h.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall))

lemma ballVol_pos {r : ℝ} (hr : 0 < r) : 0 < ballVol r :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne

def ballConstant := ballVol 8 * (192 * (Real.exp 13)^2)

theorem inner_gap (hf : IsTest f) :
    ballVol 4 * (∫ x in Metric.ball z 4, f x ^ 2) - 2 * (∫ x, probe z x * f x)^2 ≤
      ballConstant * defect z f := by
  let e (k : ℕ) : ℝ := 1/(k+1 : ℝ)
  have he (k) : 0 < e k := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : ∀ᵐ x : R3, 0 < ‖x-z‖ := by
    have hσ : IsRelative (ContinuousLinearMap.id ℝ R3) id := fun _ => rfl
    exact (hσ.ae_ne z).mono fun x hx => norm_pos_iff.mpr hx
  have hd : Tendsto (fun k => ∫ x, radialInv z (e k) x * ‖f x‖^2) atTop
      (𝓝 (∫ x, -(atomicPotential z x * ‖f x‖^2))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => -(atomicPotential z x * ‖f x‖^2))
      (fun k => ?_) (hf.integrable_potential (atomic_locallyIntegrable z)).neg
      (fun k => ?_) ?_
    · have hr : Continuous (radialInv z (e k)) :=
        ((continuous_id.sub continuous_const).norm.pow 2 |>.add continuous_const).sqrt.inv₀
          (fun x => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (he k))).ne')
      exact (hr.mul (hf.smooth.continuous.norm.pow 2)).aestronglyMeasurable
    · filter_upwards [hz] with x hx
      have hk := he k
      rw [atomicPotential, neg_mul, neg_neg, one_div, dist_eq_norm, radialInv,
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ hx ?_) (sq_nonneg _)
      simpa using Real.sqrt_le_sqrt (le_add_of_nonneg_right (he k).le :
        ‖x-z‖^2 ≤ ‖x-z‖^2 + e k)
    · filter_upwards [hz] with x hx
      have hlim : Tendsto (fun k => Real.sqrt (‖x-z‖^2 + e k)) atTop (𝓝 ‖x-z‖) := by
        have hh := (ht.const_add (‖x-z‖^2)).sqrt
        rw [add_zero, Real.sqrt_sq hx.le] at hh
        exact hh
      rw [atomicPotential, neg_mul, neg_neg, one_div, dist_eq_norm]
      exact (hlim.inv₀ hx.ne').mul_const _
  have he₁ (k : ℕ) : e k ≤ 1 := by
    unfold e
    rw [div_le_iff₀ (by positivity)]
    simp
  have ht' : Tendsto (fun k => ∫ x in Metric.ball z 4, weight z (e k) x * f x) atTop
      (𝓝 (∫ x, probe z x * f x)) := by
    have hp : (∫ x, probe z x * f x) = ∫ x in Metric.ball z 4, weight z 0 x * f x := by
      rw [← integral_indicator measurableSet_ball]
      exact integral_congr_ae (ae_of_all _ fun x => by by_cases h : x ∈ Metric.ball z 4 <;> simp [probe,h])
    rw [hp]
    refine tendsto_integral_of_dominated_convergence (fun x => Real.exp 13 * ‖f x‖)
      (fun k => ((weight_smooth z (he k)).continuous.mul hf.smooth.continuous).aestronglyMeasurable)
      ((hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact).norm.const_mul _).integrableOn
      (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ weight z (e k) x from (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (weight_bounds z (he₁ k) x
        (Metric.ball_subset_ball (by norm_num : (4:ℝ) ≤ 12) hx)).2 (norm_nonneg _)
    · exact ae_of_all _ (fun x => (((ht.const_add (‖x-z‖^2)).sqrt).rexp).mul_const _)
  rw [integral_neg] at hd
  have hB : 0 < ballConstant := by
    unfold ballConstant
    have : 0 < ballVol 8 := ballVol_pos (by norm_num)
    positivity
  unfold defect
  rw [show 2*(∫ x, atomicPotential z x * ‖f x‖^2) =
    -(2 * -(∫ x, atomicPotential z x * ‖f x‖^2)) by ring,← sub_eq_add_neg]
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub ((ht'.pow 2).const_mul 2))
    ((tendsto_const_nhds.sub (hd.const_mul 2)).const_mul ballConstant) fun k => ?_
  have hw : IsTest (fun y => weight z (e k) y * f y) :=
    ⟨(weight_smooth z (he k)).mul hf.smooth,hf.compact.mul_left⟩
  have h4 : 0 < ballVol 4 := ballVol_pos (by norm_num)
  have h8 : 0 < ballVol 8 := ballVol_pos (by norm_num)
  refine le_trans ?_ ((ball_poincare z hw).trans ?_)
  · refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ h4.le) le_rfl
    have h1 : Integrable (fun x => f x ^ 2) := by
      simpa [Real.norm_eq_abs] using hf.memLp.integrable_norm_pow two_ne_zero
    have h2 : Integrable (fun x => (weight z (e k) x * f x) ^ 2) := by
      simpa only [Real.norm_eq_abs,sq_abs] using hw.memLp.integrable_norm_pow two_ne_zero
    refine integral_mono_ae h1.integrableOn h2.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (Real.one_le_exp (Real.sqrt_nonneg _)))
  · unfold ballConstant
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (weighted_gradient z (he k) (he₁ k) hf) (by norm_num)) h8.le

def gapDenominator := 2 * ballVol 4 + 16 * ballConstant
def atomicGap := ballVol 4 / (2 * gapDenominator)
def probeCost := 16 / gapDenominator

theorem gapDenominator_pos : 0 < gapDenominator := by
  have : 0 < ballVol 4 := ballVol_pos (by norm_num)
  have : 0 < ballVol 8 := ballVol_pos (by norm_num)
  unfold gapDenominator ballConstant
  positivity

theorem atomicGap_pos : 0 < atomicGap :=
  div_pos (ballVol_pos (by norm_num)) (mul_pos (by norm_num) gapDenominator_pos)

theorem probeCost_pos : 0 < probeCost := div_pos (by norm_num) gapDenominator_pos

/-- The same compact probe and uniform positive gap apply at every nucleus. -/
theorem atomic_probe_gap (hf : IsTest f) :
    (-1/2 + atomicGap) * (∫ x, ‖f x‖ ^ 2) ≤
      potentialForm (atomicPotential z) f + probeCost * (∫ x, probe z x * f x)^2 := by
  have hb := inner_gap z hf
  have ht := mul_le_mul_of_nonneg_left (tail_gap z hf) (ballVol_pos (by norm_num : (0:ℝ) < 4)).le
  have hd := gapDenominator_pos
  unfold atomicGap probeCost potentialForm
  field_simp
  unfold gapDenominator
  unfold defect at ht hb
  linarith

theorem atomic_orthogonal_gap (hf : IsTest f) (ho : (∫ x, probe z x * f x) = 0) :
    (-1/2 + atomicGap) * (∫ x, ‖f x‖ ^ 2) ≤ potentialForm (atomicPotential z) f := by
  simpa [ho] using atomic_probe_gap z hf

lemma probe_support {x : R3} (h : probe z x ≠ 0) : dist x z < 4 := by
  by_contra hn
  exact h (Set.indicator_of_notMem (show x ∉ Metric.ball z 4 from hn) _)

theorem atomic_probe_gap_complex {u : R3 → ℂ} (hu : IsTest u) :
    (-1/2 + atomicGap) * (∫ x, ‖u x‖ ^ 2) ≤
      potentialForm (atomicPotential z) u + probeCost * ‖∫ x, probe z x • u x‖^2 := by
  have hr : IsTest (fun x => (u x).re) := hu.clm Complex.reCLM
  have hi : IsTest (fun x => (u x).im) := hu.clm Complex.imCLM
  have hn : (∫ x, ‖u x‖ ^ 2) = (∫ x, ‖(u x).re‖ ^ 2) + ∫ x, ‖(u x).im‖ ^ 2 := by
    rw [← integral_add (hr.memLp.integrable_norm_pow two_ne_zero)
      (hi.memLp.integrable_norm_pow two_ne_zero)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [norm_sq_eq_re_im, Real.norm_eq_abs])
  have hp := L2Limit.integrable_smul (probe_mem z) hu.memLp
  have hrp := integral_re hp
  have hip := integral_im hp
  simp only [RCLike.re_to_complex,RCLike.im_to_complex,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hrp hip
  rw [potentialForm_re_im _ (atomic_locallyIntegrable z) hu,hn,norm_sq_eq_re_im,← hrp,← hip]
  linarith [atomic_probe_gap z hr,atomic_probe_gap z hi]

theorem atomic_orthogonal_gap_complex {u : R3 → ℂ} (hu : IsTest u)
    (ho : (∫ x, probe z x • u x) = 0) :
    (-1/2 + atomicGap) * (∫ x, ‖u x‖ ^ 2) ≤ potentialForm (atomicPotential z) u := by
  simpa only [ho,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using atomic_probe_gap_complex z hu

end MolecularGround.Fractional.Trimer.Hydrogen
