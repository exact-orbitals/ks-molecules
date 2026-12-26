module

public import MolecularGround.Analysis.Limits
public import MolecularGround.Analysis.Translations
public import MolecularGround.Analysis.StateSpace

/-!
# Rotations in the plane of two coordinates

`rotation h t` rotates the coordinates `p ≠ q` of `ℝ^ι` by the angle `t` and keeps the others.
`H²` and its norms are invariant (`HasH2Laplacian.comp_isometry`). If `|x| f` and `|x| ∇f` are in
`L²`, then `f ∘ rotation h t - f` has the order `t` in `L²`
(`HasH1Gradient.eLpNorm_rotation_sub_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] {p q : ι}

/-! ## The rotations -/

/-- The rotation as a linear map. -/
def rotationL (p q : ι) (t : ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := x + ((Real.cos t - 1) * x p - Real.sin t * x q) • EuclideanSpace.single p (1 : ℝ) +
    (Real.sin t * x p + (Real.cos t - 1) * x q) • EuclideanSpace.single q (1 : ℝ)
  map_add' x y := by
    simp only [PiLp.add_apply]
    module
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

omit [Fintype ι] in
lemma rotationL_apply (t : ℝ) (x : EuclideanSpace ℝ ι) : rotationL p q t x =
    x + ((Real.cos t - 1) * x p - Real.sin t * x q) • EuclideanSpace.single p (1 : ℝ) +
      (Real.sin t * x p + (Real.cos t - 1) * x q) • EuclideanSpace.single q (1 : ℝ) := rfl

lemma norm_add_single_sq (h : p ≠ q) (x : EuclideanSpace ℝ ι) (a b : ℝ) :
    ‖x + a • EuclideanSpace.single p (1 : ℝ) + b • EuclideanSpace.single q (1 : ℝ)‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * a * x p + 2 * b * x q + a ^ 2 + b ^ 2 := by
  have h1 : ⟪EuclideanSpace.single p (1 : ℝ), EuclideanSpace.single q (1 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left, h]
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, h1, norm_smul, norm_smul,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp
  ring

/-- The rotation of the coordinates `p` and `q` by the angle `t`. -/
def rotation (h : p ≠ q) (t : ℝ) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometry.toLinearIsometryEquiv ⟨rotationL p q t, fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), rotationL_apply, norm_add_single_sq h]
    linear_combination (x p ^ 2 + x q ^ 2) * Real.sin_sq_add_cos_sq t⟩ rfl

variable (h : p ≠ q)

lemma rotation_apply (t : ℝ) (x : EuclideanSpace ℝ ι) : rotation h t x =
    x + ((Real.cos t - 1) * x p - Real.sin t * x q) • EuclideanSpace.single p (1 : ℝ) +
      (Real.sin t * x p + (Real.cos t - 1) * x q) • EuclideanSpace.single q (1 : ℝ) := rfl

lemma rotation_apply_left (t : ℝ) (x : EuclideanSpace ℝ ι) :
    rotation h t x p = Real.cos t * x p - Real.sin t * x q := by
  simp [rotation_apply, h]
  ring

lemma rotation_apply_right (t : ℝ) (x : EuclideanSpace ℝ ι) :
    rotation h t x q = Real.sin t * x p + Real.cos t * x q := by
  simp [rotation_apply, h.symm]
  ring

lemma rotation_apply_of_ne (t : ℝ) (x : EuclideanSpace ℝ ι) {i : ι} (hp : i ≠ p) (hq : i ≠ q) :
    rotation h t x i = x i := by
  simp [rotation_apply, hp, hq]

lemma rotation_rotation (s t : ℝ) (x : EuclideanSpace ℝ ι) :
    rotation h s (rotation h t x) = rotation h (s + t) x := by
  ext i
  by_cases hp : i = p
  · subst hp
    simp only [rotation_apply_left, rotation_apply_right, Real.cos_add, Real.sin_add]
    ring
  by_cases hq : i = q
  · subst hq
    simp only [rotation_apply_left, rotation_apply_right, Real.cos_add, Real.sin_add]
    ring
  simp only [rotation_apply_of_ne h _ _ hp hq]

lemma rotation_zero (x : EuclideanSpace ℝ ι) : rotation h 0 x = x := by
  simp [rotation_apply]

/-- The generator of the rotations. -/
def rotationGenerator (p q : ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.proj p).smulRight (EuclideanSpace.single q (1 : ℝ)) -
    (EuclideanSpace.proj q).smulRight (EuclideanSpace.single p (1 : ℝ))

lemma rotationGenerator_apply (x : EuclideanSpace ℝ ι) : rotationGenerator p q x =
    x p • EuclideanSpace.single q (1 : ℝ) - x q • EuclideanSpace.single p (1 : ℝ) := rfl

lemma abs_rotationGenerator_le (x : EuclideanSpace ℝ ι) (i : ι) :
    |rotationGenerator p q x i| ≤ 2 * ‖x‖ := by
  have h1 : ∀ j, |x j| ≤ ‖x‖ := fun j => PiLp.norm_apply_le x j
  have h2 : ∀ j k : ι, |EuclideanSpace.single j (1 : ℝ) k| ≤ 1 := fun j k => by
    rw [PiLp.single_apply]
    split_ifs <;> simp
  rw [rotationGenerator_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (h2 _ _)).trans (h1 p))
    ((mul_le_of_le_one_right (abs_nonneg _) (h2 _ _)).trans (h1 q))

lemma hasDerivAt_rotation (x : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s => rotation h s x) (rotationGenerator p q (rotation h t x)) t := by
  have h1 := (((((Real.hasDerivAt_cos t).sub_const 1).mul_const (x p)).sub
    ((Real.hasDerivAt_sin t).mul_const (x q))).smul_const
      (EuclideanSpace.single p (1 : ℝ))).const_add x
  have h2 := h1.add ((((Real.hasDerivAt_sin t).mul_const (x p)).add
    (((Real.hasDerivAt_cos t).sub_const 1).mul_const (x q))).smul_const
      (EuclideanSpace.single q (1 : ℝ)))
  refine h2.congr_deriv ?_
  rw [rotationGenerator_apply, rotation_apply_left, rotation_apply_right]
  module

lemma norm_rotation_sub_le (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖rotation h t x - x‖ ≤ |t| * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : rotation h t x - x =
      0 + ((Real.cos t - 1) * x p - Real.sin t * x q) • EuclideanSpace.single p (1 : ℝ) +
        (Real.sin t * x p + (Real.cos t - 1) * x q) • EuclideanSpace.single q (1 : ℝ) := by
    rw [rotation_apply]
    module
  have h2 : x p ^ 2 + x q ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ {p, q}) fun i _ _ => sq_nonneg (x i))
    rw [Finset.sum_pair h]
  have h3 := Real.one_sub_sq_div_two_le_cos (x := t)
  rw [h1, norm_add_single_sq h, mul_pow, sq_abs]
  simp only [norm_zero, PiLp.zero_apply]
  have h4 := Real.sin_sq_add_cos_sq t
  have h5 : 0 ≤ x p ^ 2 + x q ^ 2 := by positivity
  calc _ = (2 - 2 * Real.cos t) * (x p ^ 2 + x q ^ 2) := by
        linear_combination (x p ^ 2 + x q ^ 2) * h4
    _ ≤ t ^ 2 * (x p ^ 2 + x q ^ 2) := mul_le_mul_of_nonneg_right (by linarith) h5
    _ ≤ t ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)

/-! ## Functions under an isometry -/

section Isometry

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (T : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)

omit [DecidableEq ι] in
lemma IsTest.comp_isometry {η : EuclideanSpace ℝ ι → ℝ} (hη : IsTest η) :
    IsTest fun x => η (T x) :=
  ⟨hη.smooth.comp T.contDiff, hη.compact.comp_homeomorph T.toHomeomorph⟩

/-- The derivative of a function under an isometry. -/
lemma partialDeriv_eq_sum_comp {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ ∞ η) (i : ι)
    (x : EuclideanSpace ℝ ι) : partialDeriv i η x =
      ∑ j, T (EuclideanSpace.single i 1) j * partialDeriv j (fun y => η (T.symm y)) (T x) := by
  have h1 : HasFDerivAt (fun y => η (T.symm y))
      ((fderiv ℝ η (T.symm (T x))).comp (T.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
      (T x) := (hη.differentiable (by simp) _).hasFDerivAt.comp (T x)
        (T.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt
  have h2 := fderiv_apply_eq_sum (fun y => η (T.symm y)) (T x) (T (EuclideanSpace.single i 1))
  rw [h1.fderiv] at h2
  simp only [smul_eq_mul] at h2
  rw [← h2, ContinuousLinearMap.comp_apply, T.symm_apply_apply, partialDeriv]
  change _ = fderiv ℝ η x (T.symm (T _))
  rw [T.symm_apply_apply]

omit [DecidableEq ι] in
lemma laplacian_comp_isometry {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ ∞ η)
    (x : EuclideanSpace ℝ ι) :
    Δ (fun y => η (T y)) x = Δ η (T x) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map T)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).iteratedFDeriv_comp_right hη x
    (i := 2) (by simp)
  refine (congrArg (· ![b i, b i]) h1).trans ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ 2 η (T x) _ = _
  congr 1
  funext j
  fin_cases j <;> simp

/-- `H¹` is invariant under isometries. -/
lemma HasH1Gradient.comp_isometry {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F}
    (h : HasH1Gradient f g) : HasH1Gradient (fun x => f (T x))
      fun i x => ∑ j, T (EuclideanSpace.single i 1) j • g j (T x) := by
  have hT := T.measurePreserving
  refine ⟨h.memLp.comp_measurePreserving hT, fun i => memLp_finsetSum _ fun j _ =>
    ((h.memLp_gradient j).comp_measurePreserving hT).const_smul _, fun η hη i => ?_⟩
  have hη' := hη.comp_isometry T.symm
  have i1 : ∀ j, Integrable fun x => partialDeriv j (fun y => η (T.symm y)) (T x) • f (T x) :=
    fun j => hT.integrable_comp_of_integrable
      (L2Limit.integrable_smul (hη'.partialDeriv j).memLp h.memLp)
  have i2 : ∀ j, Integrable fun x => η x • g j (T x) := fun j =>
    L2Limit.integrable_smul hη.memLp ((h.memLp_gradient j).comp_measurePreserving hT)
  have h1 : ∀ j, ∫ x, partialDeriv j (fun y => η (T.symm y)) (T x) • f (T x) =
      -∫ x, η x • g j (T x) := by
    intro j
    rw [hT.integral_comp T.toHomeomorph.measurableEmbedding fun y =>
      partialDeriv j (fun y => η (T.symm y)) y • f y, h.weak _ hη' j,
      ← hT.integral_comp T.toHomeomorph.measurableEmbedding]
    simp only [T.symm_apply_apply]
  have i3 : ∀ j, Integrable fun x => T (EuclideanSpace.single i 1) j •
      partialDeriv j (fun y => η (T.symm y)) (T x) • f (T x) := fun j => (i1 j).smul _
  have i4 : ∀ j, Integrable fun x => η x • T (EuclideanSpace.single i 1) j • g j (T x) :=
    fun j => by
      have i5 : Integrable fun x => T (EuclideanSpace.single i 1) j • η x • g j (T x) :=
        (i2 j).smul _
      simpa only [smul_comm (η _)] using i5
  simp only [partialDeriv_eq_sum_comp T hη.smooth i, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [integral_finsetSum _ fun j _ => i3 j, integral_finsetSum _ fun j _ => i4 j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul, h1 j]
  simp only [smul_comm (η _), integral_smul, smul_neg]

/-- `H²` is invariant under isometries. -/
lemma HasH2Laplacian.comp_isometry {f l : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F} (h : HasH2Laplacian f g l) :
    HasH2Laplacian (fun x => f (T x))
      (fun i x => ∑ j, T (EuclideanSpace.single i 1) j • g j (T x)) fun x => l (T x) := by
  have hT := T.measurePreserving
  refine ⟨h.hasH1Gradient.comp_isometry T, h.memLp_laplacian.comp_measurePreserving hT,
    fun η hη => ?_⟩
  have h1 : ∀ x, Δ η x = Δ (fun y => η (T.symm y)) (T x) := fun x => by
    rw [laplacian_comp_isometry T.symm hη.smooth, T.symm_apply_apply]
  simp only [h1]
  rw [hT.integral_comp T.toHomeomorph.measurableEmbedding fun y =>
    Δ (fun y => η (T.symm y)) y • f y, h.weak _ (hη.comp_isometry T.symm),
    ← hT.integral_comp T.toHomeomorph.measurableEmbedding]
  simp only [T.symm_apply_apply]

end Isometry

/-! ## Differences -/

section Difference

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] (h : p ≠ q)

/-- The difference of a smooth function and its rotated copy is an integral of its derivative. -/
lemma integral_sq_rotation_sub_le_of_isTest [CompleteSpace F] {u : EuclideanSpace ℝ ι → F}
    (hu : IsTest u) (t : ℝ) : ∫ x, ‖u (rotation h t x) - u x‖ ^ 2 ≤
      t ^ 2 * ∫ x, ‖∑ i, rotationGenerator p q x i • partialDeriv i u x‖ ^ 2 := by
  set G : EuclideanSpace ℝ ι → F := fun x => ∑ i, rotationGenerator p q x i • partialDeriv i u x
    with hG
  have hGc : Continuous G := by
    refine continuous_finsetSum _ fun i _ => Continuous.smul ?_
      (hu.partialDeriv i).smooth.continuous
    exact (EuclideanSpace.proj i).continuous.comp (rotationGenerator p q).continuous
  have hr : Continuous fun z : ℝ × EuclideanSpace ℝ ι => rotation h (z.1 * t) z.2 := by
    simp only [rotation_apply]
    fun_prop
  -- The integral along the path.
  have h1 : ∀ x, u (rotation h t x) - u x =
      ∫ s, (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s • t • G (rotation h (s * t) x) := by
    intro x
    have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (rotation h (s * t) x))
        (t • G (rotation h (s * t) x)) s := fun s => by
      have h3 := (hasDerivAt_rotation h x (s * t)).scomp s ((hasDerivAt_id s).mul_const t)
      have h4 := (hu.smooth.differentiable (by simp)
        (rotation h (s * t) x)).hasFDerivAt.comp_hasDerivAt
        s h3
      refine h4.congr_deriv ?_
      rw [one_mul, map_smul, fderiv_apply_eq_sum]
    have hc : Continuous fun s : ℝ => t • G (rotation h (s * t) x) :=
      (hGc.comp (hr.comp (continuous_id.prodMk continuous_const))).const_smul t
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h2 s)
      (hc.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, rotation_zero] at h5
    rw [← h5, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs]
  -- The square of the derivative is integrable.
  have hG2 : Integrable fun x => ‖G x‖ ^ 2 := by
    have h2 : Continuous fun x => ‖G x‖ ^ 2 := hGc.norm.pow 2
    refine h2.integrable_of_hasCompactSupport (hu.compact.mono' fun x hx => ?_)
    by_contra h3
    refine hx ?_
    have h4 : ∀ i, partialDeriv i u x = 0 := fun i =>
      partialDeriv_eq_zero_of_notMem_tsupport h3 i
    simp [hG, h4]
  set ζ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) with hζ
  have hζ0 : ∀ s, |ζ s| = ζ s := fun s =>
    abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) s)
  have hζi : Integrable ζ :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hζ1 : ∫ s, ζ s = 1 := by simp [hζ, integral_indicator_one measurableSet_Icc]
  have hm : Continuous fun z : ℝ × EuclideanSpace ℝ ι => t • G (rotation h (z.1 * t) z.2) :=
    (hGc.comp hr).const_smul t
  have h6 : ∀ s, ∫ x, ‖t • G (rotation h (s * t) x)‖ ^ 2 = t ^ 2 * ∫ x, ‖G x‖ ^ 2 := fun s => by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul]
    exact congrArg _ ((rotation h (s * t)).measurePreserving.integral_comp
      (rotation h (s * t)).toHomeomorph.measurableEmbedding fun x => ‖G x‖ ^ 2)
  have h7 : Integrable (fun z : ℝ × EuclideanSpace ℝ ι =>
      |ζ z.1| * ‖t • G (rotation h (z.1 * t) z.2)‖ ^ 2) (volume.prod volume) := by
    refine (integrable_prod_iff (hζi.abs.aestronglyMeasurable.comp_fst.mul
      (hm.norm.pow 2).aestronglyMeasurable)).2 ⟨ae_of_all _ fun s => ?_, ?_⟩
    · have h8 := (((rotation h (s * t)).measurePreserving.integrable_comp_of_integrable
        hG2).const_mul (t ^ 2)).const_mul |ζ s|
      refine h8.congr (ae_of_all _ fun x => ?_)
      simp [norm_smul, mul_pow]
    · refine (hζi.abs.mul_const (t ^ 2 * ∫ x, ‖G x‖ ^ 2)).congr (ae_of_all _ fun s => ?_)
      change _ = ∫ x, ‖|ζ s| * ‖t • G (rotation h (s * t) x)‖ ^ 2‖
      simp only [Real.norm_of_nonneg (mul_nonneg (abs_nonneg (ζ s)) (sq_nonneg _))]
      rw [integral_const_mul, h6]
  have h8 : ∀ᵐ x, ‖u (rotation h t x) - u x‖ ^ 2 ≤
      ∫ s, |ζ s| * ‖t • G (rotation h (s * t) x)‖ ^ 2 := by
    filter_upwards [h7.prod_left_ae] with x hx
    have h9 := (sq_norm_integral_smul_le hζi (v := fun s => t • G (rotation h (s * t) x))
      (hm.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable hx).2
    simpa only [h1 x, hζ0, hζ1, one_mul] using h9
  have h9 : Integrable fun x => ‖u (rotation h t x) - u x‖ ^ 2 := by
    refine h7.integral_prod_right.mono' ?_ (h8.mono fun x hx => ?_)
    · exact (((hu.smooth.continuous.comp (rotation h t).continuous).sub
        hu.smooth.continuous).norm.pow 2).aestronglyMeasurable
    · rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine (integral_mono_ae h9 h7.integral_prod_right h8).trans (le_of_eq ?_)
  rw [← integral_prod_symm _ h7, integral_prod _ h7]
  simp only [integral_const_mul, h6]
  rw [integral_mul_const]
  simp only [hζ0, hζ1, one_mul, hG]

omit [DecidableEq ι] in
/-- A cutoff that depends on the distance only. -/
lemma isTest_radialCutoff (k : ℕ) :
    IsTest fun x : EuclideanSpace ℝ ι => Real.smoothTransition (2 - ‖x‖ ^ 2 / (k + 1) ^ 2) := by
  refine ⟨Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)), ?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall 0 (2 * ((k : ℝ) + 1))) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  have h1 : (0 : ℝ) < k + 1 := by positivity
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  nlinarith

/-- **The difference of a function in `H¹` and its rotated copy.** -/
theorem HasH1Gradient.integral_sq_rotation_sub_le [CompleteSpace F] {f : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F} (hf : HasH1Gradient f g)
    (hG : MemLp (fun x => ∑ i, rotationGenerator p q x i • g i x) 2 volume) (t : ℝ) :
    ∫ x, ‖f (rotation h t x) - f x‖ ^ 2 ≤
      t ^ 2 * ∫ x, ‖∑ i, rotationGenerator p q x i • g i x‖ ^ 2 := by
  have hT := (rotation h t).measurePreserving
  have hJ : ∀ i, Continuous fun x : EuclideanSpace ℝ ι => rotationGenerator p q x i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (rotationGenerator p q).continuous
  -- Functions with compact support.
  have key : ∀ (v : EuclideanSpace ℝ ι → F) (dv : ι → EuclideanSpace ℝ ι → F),
      HasH1Gradient v dv → HasCompactSupport v → ∫ x, ‖v (rotation h t x) - v x‖ ^ 2 ≤
        t ^ 2 * ∫ x, ‖∑ i, rotationGenerator p q x i • dv i x‖ ^ 2 := by
    intro v dv hv hc
    obtain ⟨K, hK, u, hu, h0, h1, -⟩ := hv.exists_smoothing_compact hc
    have h2 := (L2Limit.sum (s := Finset.univ) fun i _ => (h1 i).smul_continuous hK (hJ i))
    have h3 : L2Limit Set.univ (fun k x => u k (rotation h t x)) fun x => v (rotation h t x) :=
      .of_integral_sq_sub (fun k => (h0.memLp k).comp_measurePreserving hT)
        (h0.memLp_limit.comp_measurePreserving hT)
        (h0.tendsto_integral_sq_sub.congr fun k => (hT.integral_comp
          (rotation h t).toHomeomorph.measurableEmbedding fun x => ‖u k x - v x‖ ^ 2).symm)
    have h4 := (h3.add (h0.mono_univ.const_smul (-1))).tendsto_integral_sq
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h4
    exact le_of_tendsto_of_tendsto' h4 (h2.tendsto_integral_sq.const_mul (t ^ 2)) fun k =>
      integral_sq_rotation_sub_le_of_isTest h (hu k) t
  -- Cutoffs that depend on the distance only.
  set χ : ℕ → EuclideanSpace ℝ ι → ℝ := fun k x =>
    Real.smoothTransition (2 - ‖x‖ ^ 2 / (k + 1) ^ 2) with hχ
  have hχt : ∀ k, IsTest (χ k) := isTest_radialCutoff
  have hχ1 : ∀ k x, |χ k x| ≤ 1 := fun k x => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hχd : ∀ k x, ∑ i, rotationGenerator p q x i * partialDeriv i (χ k) x = 0 := fun k x => by
    have h1 := ((hχt k).smooth.differentiable (by simp)
      (rotation h 0 x)).hasFDerivAt.comp_hasDerivAt
      0 (hasDerivAt_rotation h x 0)
    have h2 : HasDerivAt (χ k ∘ fun s => rotation h s x) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (χ k x)).congr_of_eventuallyEq (Eventually.of_forall
        fun s => ?_)
      simp only [hχ, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have h3 := h1.unique h2
    rw [rotation_zero, fderiv_apply_eq_sum] at h3
    simpa only [smul_eq_mul] using h3
  have h1 : ∀ k, ∫ x, ‖χ k (rotation h t x) • f (rotation h t x) - χ k x • f x‖ ^ 2 ≤
      t ^ 2 * ∫ x, ‖∑ i, rotationGenerator p q x i • g i x‖ ^ 2 := fun k => by
    have hb : IsBoundedSmooth (χ k) := by
      choose C hC using fun i => ((hχt k).partialDeriv i).compact.exists_bound_of_continuous
        ((hχt k).partialDeriv i).smooth.continuous
      exact ⟨(hχt k).smooth, ⟨1, hχ1 k⟩, ∑ i, |C i|, fun i x => (hC i x).trans
        ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i))
          (Finset.mem_univ i)))⟩
    refine (key _ _ (hf.mul hb) (hχt k).compact.smul_right).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t))
    have h2 : ∀ x, ∑ i, rotationGenerator p q x i • mulGradient (χ k) f g i x =
        χ k x • ∑ i, rotationGenerator p q x i • g i x := fun x => by
      simp only [mulGradient, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul,
        hχd, zero_smul, add_zero, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    simp only [h2]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG) (ae_of_all _ fun x => ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 k x)
  have hχe : ∀ x, ∀ᶠ k in atTop, χ k x = 1 := fun x => by
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
    have h2 : ‖x‖ ≤ k + 1 := (Nat.le_ceil _).trans ((Nat.cast_le.2 hk).trans (by linarith))
    refine Real.smoothTransition.one_of_one_le ?_
    have h3 : ‖x‖ ^ 2 / ((k : ℝ) + 1) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).2 (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    linarith
  have hm : ∀ k, MemLp (fun x => χ k x • f x) 2 volume := fun k =>
    memLp_smul_of_bounded (hχt k).smooth.continuous.aestronglyMeasurable (hχ1 k) hf.memLp
  refine (memLp_of_tendsto (fun k => ((hm k).comp_measurePreserving hT).sub (hm k))
    (ae_of_all _ fun x => ?_) h1).2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hχe x, hχe (rotation h t x)] with k h2 h3
  change _ = χ k (rotation h t x) • f (rotation h t x) - χ k x • f x
  rw [h2, h3, one_smul, one_smul]

/-- The same estimate for the `L²` norm. -/
theorem HasH1Gradient.eLpNorm_rotation_sub_le [CompleteSpace F] {f : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F} (hf : HasH1Gradient f g) (t : ℝ) :
    eLpNorm (fun x => f (rotation h t x) - f x) 2 volume ≤ ENNReal.ofReal |t| *
      eLpNorm (fun x => ∑ i, rotationGenerator p q x i • g i x) 2 volume := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [rotation_zero]
  by_cases hG : MemLp (fun x => ∑ i, rotationGenerator p q x i • g i x) 2 volume
  · have h1 : MemLp (fun x => f (rotation h t x) - f x) 2 volume :=
      (hf.memLp.comp_measurePreserving (rotation h t).measurePreserving).sub hf.memLp
    rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hG.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul (abs_nonneg t)]
    refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, sq_abs, toReal_eLpNorm_sq h1, toReal_eLpNorm_sq hG]
    exact hf.integral_sq_rotation_sub_le h hG t
  · rw [not_lt_top_iff.1 hG, ENNReal.mul_top (by simpa using ht)]
    exact le_top

end Difference

end MolecularGround
