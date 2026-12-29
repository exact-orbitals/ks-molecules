module

public import MolecularGround.Fractional.TrimerDirichletActualStrip
public import MolecularGround.Fractional.TrimerDirichletSignGlue
public import MolecularGround.Analysis.QuantitativeInteriorCutoff

/-! Actual smooth sign cutoffs and the vanishing mirror-strip error. -/

open Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The unit-normal coordinate measured from the mirror. -/
def signedMirrorDistance (x : R3) : ℝ := g.mirrorHeight x / ‖g.mirrorAxis‖

private theorem signedMirrorDistance_hasFDerivAt (x : R3) :
    HasFDerivAt g.signedMirrorDistance (innerSL ℝ g.mirrorUnitNormal) x := by
  let b := g.mirrorAxis
  have he : g.signedMirrorDistance = fun y => ⟪g.mirrorUnitNormal, y⟫_ℝ -
      ‖b‖⁻¹ * (⟪g.position 1, b⟫_ℝ + ‖b‖ ^ 2 / 2) := by
    funext y
    change (⟪y - g.position 1, b⟫_ℝ - ‖b‖ ^ 2 / 2) / ‖b‖ = _
    rw [inner_sub_left, mirrorUnitNormal, real_inner_smul_left, real_inner_comm y b]
    change (⟪y, b⟫_ℝ - ⟪g.position 1, b⟫_ℝ - ‖b‖ ^ 2 / 2) / ‖b‖ = _
    rw [div_eq_mul_inv]
    ring
  rw [he]
  exact (innerSL ℝ g.mirrorUnitNormal).hasFDerivAt.sub_const _

private theorem signedMirrorDistance_contDiff : ContDiff ℝ ∞ g.signedMirrorDistance := by
  unfold signedMirrorDistance mirrorHeight
  let b := g.position 2 - g.position 1
  have he : (fun x : R3 => ⟪x - g.position 1, b⟫_ℝ) = fun x => (innerSL ℝ b) (x - g.position 1) := by
    funext x
    exact real_inner_comm b (x - g.position 1)
  change ContDiff ℝ ∞ (fun x => (⟪x - g.position 1, b⟫_ℝ - ‖b‖ ^ 2 / 2) / ‖b‖)
  have h : ContDiff ℝ ∞ (fun x : R3 => ⟪x - g.position 1, b⟫_ℝ) := by
    rw [he]
    exact (innerSL ℝ b).contDiff.comp (contDiff_id.sub contDiff_const)
  fun_prop

/-- A smooth bounded sign which agrees with the exact sign past unit distance. -/
def smoothSign (s : ℝ) : ℝ := Real.smoothTransition s - Real.smoothTransition (-s)

private theorem smoothSign_contDiff : ContDiff ℝ ∞ smoothSign :=
  Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp contDiff_id.neg)

private theorem smoothSign_abs_le_one (s : ℝ) : |smoothSign s| ≤ 1 := by
  unfold smoothSign
  exact abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg s, Real.smoothTransition.le_one (-s)],
    by linarith [Real.smoothTransition.le_one s, Real.smoothTransition.nonneg (-s)]⟩

private theorem smoothSign_eventually_deriv_zero {s : ℝ} (hs : 1 < |s|) : deriv smoothSign s = 0 := by
  have hneg : s < -1 ∨ 1 < s := by
    rcases lt_abs.mp hs with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  rcases hneg with hneg | hpos
  · have he : smoothSign =ᶠ[𝓝 s] fun _ => (-1 : ℝ) := by
      filter_upwards [gt_mem_nhds hneg] with y hy
      simp [smoothSign, Real.smoothTransition.zero_of_nonpos (by linarith : y ≤ 0),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -y)]
    rw [he.deriv_eq, deriv_const]
  · have he : smoothSign =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hpos] with y hy
      simp [smoothSign, Real.smoothTransition.one_of_one_le hy.le,
        Real.smoothTransition.zero_of_nonpos (by linarith : -y ≤ 0)]
    rw [he.deriv_eq, deriv_const]

private theorem smoothSign_deriv_bound : ∃ C ≥ 0, ∀ s : ℝ, |deriv smoothSign s| ≤ C := by
  obtain ⟨M, hM, hMb⟩ := smoothTransition_deriv_bound
  refine ⟨2 * M, by positivity, fun s => ?_⟩
  have hCD : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (hCD.differentiable (by simp) s).hasDerivAt.sub
    ((hCD.differentiable (by simp) (-s)).hasDerivAt.comp s (hasDerivAt_id s).neg)
  rw [show deriv smoothSign s = deriv Real.smoothTransition s - deriv Real.smoothTransition (-s) * -1 from h.deriv]
  have hh := abs_sub (deriv Real.smoothTransition s) (deriv Real.smoothTransition (-s) * -1)
  refine hh.trans ?_
  simp only [mul_neg, mul_one, abs_neg]
  linarith [hMb s, hMb (-s)]

/-- The smooth sign approximation at normal width δ. -/
def mirrorSignCutoff (δ : ℝ) (x : R3) : ℝ := smoothSign (δ⁻¹ * g.signedMirrorDistance x)

/-- The exact sign of the normal coordinate, zero on the plane. -/
def mirrorSign (x : R3) : ℝ := if 0 < g.signedMirrorDistance x then 1
  else if g.signedMirrorDistance x < 0 then -1 else 0

private theorem mirrorSignCutoff_contDiff (δ : ℝ) : ContDiff ℝ ∞ (g.mirrorSignCutoff δ) :=
  smoothSign_contDiff.comp ((g.signedMirrorDistance_contDiff).const_smul (δ⁻¹ : ℝ))

private theorem partialDeriv_mirrorSignCutoff (δ : ℝ) (i : Fin 3) (x : R3) :
    partialDeriv i (g.mirrorSignCutoff δ) x =
      deriv smoothSign (δ⁻¹ * g.signedMirrorDistance x) * (g.mirrorUnitNormal i / δ) := by
  have hd := (g.signedMirrorDistance_hasFDerivAt x).const_smul (δ⁻¹ : ℝ)
  have hstep := ((smoothSign_contDiff.differentiable (by simp)
    (δ⁻¹ * g.signedMirrorDistance x)).hasDerivAt.comp_hasFDerivAt x hd).fderiv
  unfold partialDeriv mirrorSignCutoff
  change (fderiv ℝ (smoothSign ∘ ((δ⁻¹ : ℝ) • g.signedMirrorDistance)) x) (EuclideanSpace.single i 1) = _
  rw [hstep, smul_apply, smul_apply]
  simp only [smul_eq_mul, innerSL_apply_apply]
  rw [real_inner_comm (EuclideanSpace.single i 1) (g.mirrorUnitNormal), EuclideanSpace.inner_single_left]
  simp [div_eq_mul_inv, mul_comm]

private theorem mirrorSignCutoff_tendsto (x : R3) :
    Tendsto (fun k : ℕ => g.mirrorSignCutoff (((k : ℝ) + 1)⁻¹) x) atTop (𝓝 (g.mirrorSign x)) := by
  have hd (k : ℕ) : (((k : ℝ) + 1)⁻¹)⁻¹ * g.signedMirrorDistance x =
      g.signedMirrorDistance x * ((k : ℝ) + 1) := by rw [inv_inv, mul_comm]
  rcases lt_trichotomy (g.signedMirrorDistance x) 0 with hn | hz | hp
  · obtain ⟨N, hN⟩ := exists_nat_gt (-(g.signedMirrorDistance x)⁻¹)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have ha : 1 ≤ -(g.signedMirrorDistance x * ((k : ℝ) + 1)) := by
      rw [← neg_mul, mul_comm]
      apply (div_le_iff₀ (neg_pos.mpr hn)).mp
      rw [one_div, inv_neg]
      linarith
    change g.mirrorSign x = smoothSign ((((k : ℝ) + 1)⁻¹)⁻¹ * g.signedMirrorDistance x)
    rw [hd, smoothSign,
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hn.le (by positivity : 0 ≤ (k : ℝ) + 1)),
      Real.smoothTransition.one_of_one_le ha]
    simp [mirrorSign, hn, not_lt_of_ge hn.le]
  · simp [mirrorSignCutoff, mirrorSign, hz, smoothSign]
  · obtain ⟨N, hN⟩ := exists_nat_gt ((g.signedMirrorDistance x)⁻¹)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have ha : 1 ≤ g.signedMirrorDistance x * ((k : ℝ) + 1) := by
      rw [mul_comm]
      exact (div_le_iff₀ hp).mp (by rw [one_div]; linarith)
    change g.mirrorSign x = smoothSign ((((k : ℝ) + 1)⁻¹)⁻¹ * g.signedMirrorDistance x)
    rw [hd, smoothSign,
      Real.smoothTransition.one_of_one_le ha,
      Real.smoothTransition.zero_of_nonpos (by linarith : -(g.signedMirrorDistance x * ((k : ℝ) + 1)) ≤ 0)]
    simp [mirrorSign, hp]

private theorem signedMirrorDistance_reflect (x : R3) :
    g.signedMirrorDistance (g.reflect x) = -g.signedMirrorDistance x := by
  unfold signedMirrorDistance
  rw [g.mirrorHeight_reflect, neg_div]

private theorem mem_positiveMirrorStrip_iff {δ : ℝ} {x : R3} :
    x ∈ g.positiveMirrorStrip δ ↔ 0 < g.signedMirrorDistance x ∧ g.signedMirrorDistance x ≤ δ := by
  have hb : 0 < ‖g.mirrorAxis‖ := norm_pos_iff.mpr g.mirrorAxis_ne_zero
  change (0 < g.mirrorHeight x ∧ g.mirrorHeight x ≤ δ * ‖g.mirrorAxis‖) ↔
    0 < g.mirrorHeight x / ‖g.mirrorAxis‖ ∧ g.mirrorHeight x / ‖g.mirrorAxis‖ ≤ δ
  rw [div_le_iff₀ hb, div_pos_iff_of_pos_right hb]

private theorem mirrorStrip_measurable (δ : ℝ) : MeasurableSet (g.positiveMirrorStrip δ) := by
  have he : g.positiveMirrorStrip δ = g.signedMirrorDistance ⁻¹' Set.Ioc 0 δ := by
    ext x
    exact g.mem_positiveMirrorStrip_iff
  rw [he]
  exact g.signedMirrorDistance_contDiff.continuous.measurable measurableSet_Ioc

private theorem mirrorStrip_integral_tendsto_zero {f : R3 → ℝ} (hf : Integrable f) :
    Tendsto (fun k : ℕ => ∫ x in g.positiveMirrorStrip (((k : ℝ) + 1)⁻¹), f x) atTop (𝓝 0) := by
  let δ (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let F (k : ℕ) := (g.positiveMirrorStrip (δ k)).indicator f
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h : Tendsto (fun k => ∫ x, F k x) atTop (𝓝 (∫ _ : R3, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => (hf.indicator (g.mirrorStrip_measurable (δ k))).aestronglyMeasurable)
      hf.norm (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · change ‖(g.positiveMirrorStrip (δ k)).indicator f x‖ ≤ ‖f x‖
      by_cases hx : x ∈ g.positiveMirrorStrip (δ k) <;> simp [hx]
    · by_cases hx : 0 < g.signedMirrorDistance x
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(hδ.eventually (Iio_mem_nhds hx))] with k hk
        exact (Set.indicator_of_notMem (fun hx' => (g.mem_positiveMirrorStrip_iff.mp hx').2.not_gt hk) f).symm
      · have hz (k : ℕ) : F k x = 0 :=
          Set.indicator_of_notMem (fun hx' => hx (g.mem_positiveMirrorStrip_iff.mp hx').1) _
        simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [F, integral_indicator (g.mirrorStrip_measurable _), integral_zero] using h

private theorem reflected_strip_sq {u : R3 → ℝ} (hOdd : ∀ x, u (g.reflect x) = -u x) (δ : ℝ) :
    (∫ x in g.reflect ⁻¹' g.positiveMirrorStrip δ, ‖u x‖ ^ 2) =
      ∫ x in g.positiveMirrorStrip δ, ‖u x‖ ^ 2 := by
  have mp := g.oneBodyMirror_measurePreserving.restrict_preimage (g.mirrorStrip_measurable δ)
  have he := mp.integral_comp g.oneBodyMirror.toHomeomorph.measurableEmbedding (fun x => ‖u x‖ ^ 2)
  have hEq (x : R3) : ‖u (g.reflect x)‖ ^ 2 = ‖u x‖ ^ 2 := by rw [hOdd, norm_neg]
  simpa only [hEq] using he

private theorem sign_cutoff_strip_cost {u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (hu : HasH1Gradient u du) (hOdd : ∀ x, u (g.reflect x) = -u x) (i : Fin 3) :
    L2Limit Set.univ (fun k : ℕ => fun x =>
      partialDeriv i (g.mirrorSignCutoff (((k : ℝ) + 1)⁻¹)) x * ‖u x‖) (fun _ => 0) := by
  let δ (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let A (k : ℕ) := g.positiveMirrorStrip (δ k)
  let B (k : ℕ) := g.reflect ⁻¹' A k
  let F (k : ℕ) (x : R3) := partialDeriv i (g.mirrorSignCutoff (δ k)) x * ‖u x‖
  have hδ (k : ℕ) : 0 < δ k := by positivity
  obtain ⟨C, hC, hCd⟩ := smoothSign_deriv_bound
  have hNormal : MemLp (g.mirrorNormalGradient du) 2 volume := by
    unfold mirrorNormalGradient
    exact memLp_finsetSum _ fun j _ => (hu.memLp_gradient j).const_mul (g.mirrorUnitNormal j)
  have hi : |g.mirrorUnitNormal i| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← g.norm_mirrorUnitNormal]
    exact PiLp.norm_apply_le _ _
  have hPoint (k : ℕ) (x : R3) : ‖F k x‖ ^ 2 ≤ (C / δ k) ^ 2 *
      ((A k).indicator (fun x => ‖u x‖ ^ 2) x + (B k).indicator (fun x => ‖u x‖ ^ 2) x) := by
    have hglobal : |partialDeriv i (g.mirrorSignCutoff (δ k)) x| ≤ C / δ k := by
      rw [g.partialDeriv_mirrorSignCutoff, abs_mul, abs_div, abs_of_pos (hδ k)]
      refine (mul_le_mul (hCd _) (div_le_div_of_nonneg_right hi (hδ k).le)
        (div_nonneg (abs_nonneg _) (hδ k).le) hC).trans_eq ?_
      ring
    have hsq : ‖F k x‖ ^ 2 ≤ (C / δ k) ^ 2 * ‖u x‖ ^ 2 := by
      change ‖partialDeriv i (g.mirrorSignCutoff (δ k)) x * ‖u x‖‖ ^ 2 ≤ _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hglobal 2) (sq_nonneg _)
    by_cases hout : δ k < |g.signedMirrorDistance x|
    · have hlt : 1 < |(δ k)⁻¹ * g.signedMirrorDistance x| := by
        rw [abs_mul, abs_of_pos (inv_pos.2 (hδ k)), ← div_eq_inv_mul, lt_div_iff₀ (hδ k), one_mul]
        exact hout
      have hz : F k x = 0 := by
        dsimp only [F]
        rw [g.partialDeriv_mirrorSignCutoff, smoothSign_eventually_deriv_zero hlt, zero_mul, zero_mul]
      simp only [hz, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (add_nonneg
        (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
    · have hle := le_of_not_gt hout
      rcases lt_trichotomy 0 (g.signedMirrorDistance x) with hp | hz | hn
      · have hm : x ∈ A k := g.mem_positiveMirrorStrip_iff.mpr ⟨hp, (le_abs_self _).trans hle⟩
        rw [Set.indicator_of_mem hm]
        exact hsq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)) (sq_nonneg _))
      · have hH : g.mirrorHeight x = 0 := by
          exact (div_eq_zero_iff.mp hz.symm).resolve_right (norm_ne_zero_iff.mpr g.mirrorAxis_ne_zero)
        have hzero := hOdd x
        rw [g.reflect_eq_self_of_mirrorHeight_zero hH] at hzero
        have hzU : u x = 0 := by linarith
        simp only [F, hzU, norm_zero, mul_zero, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) (add_nonneg
          (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
      · have hm : x ∈ B k := by
          apply g.mem_positiveMirrorStrip_iff.mpr
          rw [g.signedMirrorDistance_reflect]
          exact ⟨by linarith, (neg_le_abs _).trans hle⟩
        rw [Set.indicator_of_mem hm]
        exact hsq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)) (sq_nonneg _))
  have hAM (k : ℕ) : MeasurableSet (A k) := g.mirrorStrip_measurable _
  have hBM (k : ℕ) : MeasurableSet (B k) := g.oneBodyMirror_measurePreserving.measurable (hAM k)
  have hFi (k : ℕ) : Integrable (fun x => ‖F k x‖ ^ 2) := by
    have hI := hu.memLp.integrable_norm_pow two_ne_zero
    have ha := (contDiff_partialDeriv (g.mirrorSignCutoff_contDiff (δ k)) i).continuous.aestronglyMeasurable (μ := volume)
    refine (((hI.indicator (hAM k)).add (hI.indicator (hBM k))).const_mul ((C / δ k) ^ 2)).mono_nonneg
      ((ha.mul hu.memLp.aestronglyMeasurable.norm).norm.pow 2) (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ (hPoint k))
  have hFM (k : ℕ) : MemLp (F k) 2 volume := by
    have hm := ((contDiff_partialDeriv (g.mirrorSignCutoff_contDiff (δ k)) i).continuous.aestronglyMeasurable).mul
      hu.memLp.aestronglyMeasurable.norm
    exact (memLp_two_iff_integrable_sq_norm hm).mpr (hFi k)
  refine L2Limit.of_integral_sq_sub hFM MemLp.zero' ?_
  simp only [sub_zero]
  have hz := (g.mirrorStrip_integral_tendsto_zero (hNormal.integrable_norm_pow two_ne_zero)).const_mul (C ^ 2)
  rw [mul_zero] at hz
  refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hz
  have hI := hu.memLp.integrable_norm_pow two_ne_zero
  have hInt := integral_mono (hFi k)
    (((hI.indicator (hAM k)).add (hI.indicator (hBM k))).const_mul ((C / δ k) ^ 2)) (hPoint k)
  change _ ≤ ∫ x, (C / δ k) ^ 2 * ((A k).indicator (fun x => ‖u x‖ ^ 2) x +
    (B k).indicator (fun x => ‖u x‖ ^ 2) x) at hInt
  rw [integral_const_mul, integral_add (hI.indicator (hAM k)) (hI.indicator (hBM k)),
    integral_indicator (hAM k), integral_indicator (hBM k)] at hInt
  change _ ≤ (C / δ k) ^ 2 * ((∫ x in A k, ‖u x‖ ^ 2) +
    (∫ x in g.reflect ⁻¹' A k, ‖u x‖ ^ 2)) at hInt
  rw [g.reflected_strip_sq hOdd (δ k)] at hInt
  have hS := g.positiveStrip_mass_le hu hOdd (hδ k)
  have hB := mul_le_mul_of_nonneg_left (add_le_add hS hS) (sq_nonneg (C / δ k))
  refine hInt.trans (hB.trans_eq ?_)
  field_simp [(hδ k).ne']
  simp only [δ, one_div]
  ring

/-- The actual odd absolute-value extension belongs to H1. -/
theorem oddAbs_hasH1Gradient {u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (hu : HasH1Gradient u du) (hOdd : ∀ x, u (g.reflect x) = -u x) :
    HasH1Gradient (fun x => g.mirrorSign x * ‖u x‖)
      (fun i x => g.mirrorSign x * (‖u x‖⁻¹ * ⟪u x, du i x⟫_ℝ)) := by
  have hs : Measurable g.mirrorSign := by
    unfold mirrorSign
    exact measurable_const.ite (measurableSet_lt measurable_const g.signedMirrorDistance_contDiff.continuous.measurable)
      (measurable_const.ite (measurableSet_lt g.signedMirrorDistance_contDiff.continuous.measurable measurable_const)
        measurable_const)
  have hsb : ∀ x, |g.mirrorSign x| ≤ 1 := by
    intro x
    unfold mirrorSign
    split_ifs <;> norm_num
  exact hasH1Gradient_mul_sign_of_cutoffs hu.norm
    (fun k => g.mirrorSignCutoff_contDiff (((k : ℝ) + 1)⁻¹)) hs.aestronglyMeasurable
    (fun _ _ => smoothSign_abs_le_one _) (ae_of_all _ hsb) (ae_of_all _ g.mirrorSignCutoff_tendsto)
    (g.sign_cutoff_strip_cost hu hOdd)

end MolecularGround.Fractional.EquilateralTrimer
