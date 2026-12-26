module

public import MolecularGround.Analysis.SmallCubes
public import MolecularGround.Analysis.WeightedEnergy
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The same change of every coordinate

Let `H` be a smooth function of one variable whose derivative lies between `1 / 2` and `2`
(`IsStretch`). The map `Φ` that applies `H` to every coordinate (`stretchAll`) preserves `H¹`
(`HasWeakGradient.stretchAll`). An eigenvector in these coordinates solves an equation with a
diagonal matrix (`IsStretch.equation`).
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-- A smooth function with a derivative between `1 / 2` and `2`. -/
structure IsStretch (H : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H
  half_le : ∀ s, 1 / 2 ≤ deriv H s
  le_two : ∀ s, deriv H s ≤ 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℝ → ℝ}

/-- The map that applies `H` to every coordinate. -/
def stretchAll (H : ℝ → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun p => H (x p)

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma stretchAll_apply (H : ℝ → ℝ) (x : EuclideanSpace ℝ ι) (p : ι) :
    stretchAll H x p = H (x p) := rfl

namespace IsStretch

lemma pos (h : IsStretch H) (s : ℝ) : 0 < deriv H s := by linarith [h.half_le s]

lemma differentiable (h : IsStretch H) : Differentiable ℝ H := h.smooth.differentiable (by simp)

/-- The inverse function. -/
lemma exists_inverse (h : IsStretch H) : ∃ e : ℝ ≃ₜ ℝ, (∀ s, e s = H s) ∧ ContDiff ℝ ∞ e.symm := by
  have h1 : StrictMono H := strictMono_of_deriv_pos h.pos
  have h2 : ∀ x y, x ≤ y → 1 / 2 * (y - x) ≤ H y - H x := fun x y hxy =>
    (convex_univ).mul_sub_le_image_sub_of_le_deriv h.smooth.continuous.continuousOn
      h.differentiable.differentiableOn (fun s _ => h.half_le s) x (mem_univ x) y
      (mem_univ y) hxy
  have h3 : Function.Surjective H := by
    refine h.smooth.continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop (f₁ := fun y => H 0 + 1 / 2 * y) ?_
        (tendsto_atTop_add_const_left _ _
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
      filter_upwards [eventually_ge_atTop 0] with y hy
      linarith [h2 0 y hy]
    · refine tendsto_atBot_mono' atBot (f₁ := fun y => H 0 + 1 / 2 * y) ?_
        (tendsto_atBot_add_const_left _ _
          (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2)))
      filter_upwards [eventually_le_atBot 0] with y hy
      linarith [h2 y 0 hy]
  let e : ℝ ≃ₜ ℝ := (h1.orderIsoOfSurjective H h3).toHomeomorph
  exact ⟨e, fun _ => rfl, e.contDiff_symm_deriv (f' := deriv H) (fun s => (h.pos s).ne')
    (fun s => (h.differentiable s).hasDerivAt) h.smooth⟩

omit [DecidableEq ι] in
lemma contDiff_stretchAll (h : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (stretchAll H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
  contDiff_euclidean.2 fun p => h.comp (EuclideanSpace.proj p : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff

/-- The derivative of the map. -/
def diagonal (d : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
      (Matrix.diagonal d))

lemma diagonal_apply (d : ι → ℝ) (y : EuclideanSpace ℝ ι) (p : ι) :
    diagonal d y p = d p * y p := by
  change (Matrix.toLin (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
    (Matrix.diagonal d) y) p = _
  rw [Matrix.toLin_apply]
  simp [Matrix.mulVec_diagonal, Finset.sum_apply, Pi.single_apply]

lemma det_diagonal (d : ι → ℝ) : (diagonal d).det = ∏ p, d p := by
  rw [diagonal, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_diagonal]

lemma hasFDerivAt (h : IsStretch H) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (stretchAll H) (diagonal fun p => deriv H (x p)) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  refine fun p => HasFDerivAt.hasFDerivWithinAt ?_
  have h1 := (h.differentiable (x p)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj p : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt
  refine h1.congr_fderiv ?_
  ext y
  change deriv H (x p) * y p = diagonal (fun p => deriv H (x p)) y p
  rw [diagonal_apply]

omit [DecidableEq ι] in
/-- The inverse map. -/
lemma exists_inverse_all (h : IsStretch H) : ∃ e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι,
    (∀ x, e x = stretchAll H x) ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨e, he, hs⟩ := h.exists_inverse
  have h1 : ∀ s, e.symm (H s) = s := fun s => by rw [← he, e.symm_apply_apply]
  have h2 : ∀ s, H (e.symm s) = s := fun s => by rw [← he, e.apply_symm_apply]
  have h3 := contDiff_stretchAll (ι := ι) hs
  exact ⟨⟨⟨stretchAll H, stretchAll e.symm, fun x => by ext p; exact h1 _,
    fun x => by ext p; exact h2 _⟩, (contDiff_stretchAll h.smooth).continuous, h3.continuous⟩,
    fun _ => rfl, h3⟩

omit [DecidableEq ι] in
private lemma image_univ_eq (h : IsStretch H) :
    (stretchAll H : EuclideanSpace ℝ ι → _) '' univ = univ ∧
      InjOn (stretchAll H : EuclideanSpace ℝ ι → _) univ := by
  obtain ⟨e, he, -⟩ := h.exists_inverse_all (ι := ι)
  refine ⟨?_, fun x _ y _ hxy => e.injective (by rwa [he, he])⟩
  rw [image_univ]
  exact Function.Surjective.range_eq fun y => ⟨e.symm y, by rw [← he, e.apply_symm_apply]⟩

private lemma abs_det (h : IsStretch H) (x : EuclideanSpace ℝ ι) :
    |(diagonal fun p => deriv H (x p)).det| = ∏ p, deriv H (x p) := by
  rw [det_diagonal, abs_of_pos (Finset.prod_pos fun p _ => h.pos _)]

/-- **Change of variables.** -/
lemma integral_stretchAll (h : IsStretch H) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ ι → F) :
    ∫ x : EuclideanSpace ℝ ι, (∏ p, deriv H (x p)) • f (stretchAll H x) = ∫ x, f x := by
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (h.hasFDerivAt x).hasFDerivWithinAt) (h.image_univ_eq (ι := ι)).2 f
  rw [h.image_univ_eq.1, setIntegral_univ, setIntegral_univ] at h1
  rw [h1]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [h.abs_det])

omit [DecidableEq ι] in
/-- Null sets stay null sets. -/
lemma quasiMeasurePreserving (h : IsStretch H) :
    QuasiMeasurePreserving (stretchAll H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  obtain ⟨e, he, hs⟩ := h.exists_inverse_all (ι := ι)
  refine ⟨(contDiff_stretchAll h.smooth).continuous.aemeasurable, Measure.AbsolutelyContinuous.mk
    fun s hsm hs0 => ?_⟩
  rw [Measure.map_apply (contDiff_stretchAll h.smooth).continuous.measurable hsm]
  have h1 : stretchAll H ⁻¹' s = e.symm '' s := by
    rw [e.symm.image_eq_preimage_symm, e.symm_symm]
    exact congrArg (· ⁻¹' s) (funext fun x => (he x).symm)
  rw [h1]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hs.differentiable (by simp)).differentiableOn hs0

/-- Square integrable functions stay square integrable. -/
lemma memLp_comp (h : IsStretch H) {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℝ ι → F}
    (hf : MemLp f 2 volume) : MemLp (fun x => f (stretchAll H x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => f (stretchAll H x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving h.quasiMeasurePreserving
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (h.hasFDerivAt x).hasFDerivWithinAt) (h.image_univ_eq (ι := ι)).2
    fun x => ‖f x‖ ^ 2).1
  rw [h.image_univ_eq.1, integrableOn_univ, integrableOn_univ] at h1
  have h2 := (h1 ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)).const_mul
    (2 ^ Fintype.card ι)
  refine h2.mono' (hm.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), h.abs_det, smul_eq_mul, ← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  rw [Fintype.card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.one_le_prod₀ fun p _ => by linarith [h.half_le (x p)]

lemma partialDeriv_comp (h : IsStretch H) {ζ : EuclideanSpace ℝ ι → ℝ} (hζ : ContDiff ℝ ∞ ζ) (p : ι)
    (x : EuclideanSpace ℝ ι) : partialDeriv p (fun x => ζ (stretchAll H x)) x =
      deriv H (x p) * partialDeriv p ζ (stretchAll H x) := by
  have h1 := ((hζ.differentiable (by simp) (stretchAll H x)).hasFDerivAt.comp x (h.hasFDerivAt x))
  have h2 : diagonal (fun p => deriv H (x p)) (EuclideanSpace.single p 1) =
      deriv H (x p) • EuclideanSpace.single p (1 : ℝ) := by
    ext q
    rw [diagonal_apply]
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  change fderiv ℝ (ζ ∘ stretchAll H) x _ = _
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, h2, map_smul]
  rfl

omit [DecidableEq ι] in
/-- Test functions in the new coordinates. -/
lemma exists_test (h : IsStretch H) {η : EuclideanSpace ℝ ι → ℝ} (hη : IsTest η) :
    ∃ ζ : EuclideanSpace ℝ ι → ℝ, IsTest ζ ∧ ∀ x, ζ (stretchAll H x) = η x := by
  obtain ⟨e, he, hs⟩ := h.exists_inverse_all (ι := ι)
  refine ⟨η ∘ e.symm, ⟨hη.smooth.comp hs, hη.compact.comp_homeomorph e.symm⟩, fun x => ?_⟩
  rw [Function.comp_apply, ← he, e.symm_apply_apply]

end IsStretch

section Products

variable {c : ℝ → ℝ}

omit [DecidableEq ι] in
lemma contDiff_coordinate (hc : ContDiff ℝ ∞ c) (q : ι) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ ι => c (x q) :=
  hc.comp (EuclideanSpace.proj q : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff

omit [DecidableEq ι] in
lemma contDiff_coordinate_prod (hc : ContDiff ℝ ∞ c) (s : Finset ι) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ ι => ∏ q ∈ s, c (x q) :=
  contDiff_prod fun q _ => contDiff_coordinate hc q

lemma partialDeriv_coordinate_prod_of_notMem (hc : ContDiff ℝ ∞ c) {p : ι} {s : Finset ι}
    (hp : p ∉ s) (x : EuclideanSpace ℝ ι) : partialDeriv p (fun x => ∏ q ∈ s, c (x q)) x = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [partialDeriv]
  | insert a s ha ih =>
    rw [Finset.mem_insert, not_or] at hp
    simp only [Finset.prod_insert ha]
    rw [partialDeriv_mul ((contDiff_coordinate hc a).differentiable (by simp) x)
      ((contDiff_coordinate_prod hc s).differentiable (by simp) x), ih hp.2,
      partialDeriv_coordinate hc, ite_eq_right hp.1]
    simp

lemma partialDeriv_coordinate_prod (hc : ContDiff ℝ ∞ c) (p : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv p (fun x => ∏ q, c (x q)) x =
      deriv c (x p) * ∏ q ∈ Finset.univ.erase p, c (x q) := by
  simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  rw [partialDeriv_mul ((contDiff_coordinate hc p).differentiable (by simp) x)
    ((contDiff_coordinate_prod hc _).differentiable (by simp) x),
    partialDeriv_coordinate_prod_of_notMem hc (Finset.notMem_erase p _),
    partialDeriv_coordinate hc, ite_eq_left rfl]
  ring

end Products

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ ι → F}
  {g : ι → EuclideanSpace ℝ ι → F}

lemma IsStretch.contDiff_inv (h : IsStretch H) : ContDiff ℝ ∞ fun s => (deriv H s)⁻¹ :=
  (contDiff_infty_iff_deriv.1 h.smooth).2.inv fun s => (h.pos s).ne'

/-- The weak gradient in the new coordinates. -/
lemma HasWeakGradient.stretchAll (hf : HasWeakGradient f g) (h : IsStretch H) :
    HasWeakGradient (fun x => f (stretchAll H x))
      fun p x => deriv H (x p) • g p (stretchAll H x) := by
  intro η hη p
  set b : EuclideanSpace ℝ ι → ℝ := fun x => ∏ q ∈ Finset.univ.erase p, (deriv H (x q))⁻¹ with hb
  have hbs : ContDiff ℝ ∞ b := contDiff_coordinate_prod h.contDiff_inv _
  have hJ : ∀ x : EuclideanSpace ℝ ι, (∏ q, deriv H (x q)) * b x = deriv H (x p) := fun x => by
    simp only [hb]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Finset.prod_inv_distrib,
      mul_assoc, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun q _ => (h.pos _).ne'), mul_one]
  obtain ⟨ζ, hζ, hζη⟩ := h.exists_test (η := fun x => η x * b x)
    ⟨hη.smooth.mul hbs, hη.compact.mul_right⟩
  have h1 : ∀ x, deriv H (x p) * partialDeriv p ζ (MolecularGround.stretchAll H x) =
      partialDeriv p η x * b x := fun x => by
    rw [← h.partialDeriv_comp hζ.smooth, funext hζη,
      partialDeriv_mul (hη.smooth.differentiable (by simp) x) (hbs.differentiable (by simp) x),
      partialDeriv_coordinate_prod_of_notMem h.contDiff_inv (Finset.notMem_erase p _), mul_zero,
      zero_add]
  have h2 := hf ζ hζ p
  rw [← h.integral_stretchAll, ← h.integral_stretchAll (fun x => ζ x • g p x)] at h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h2.trans (congrArg Neg.neg
    (integral_congr_ae (ae_of_all _ fun x => ?_))))
  · dsimp only
    rw [smul_smul]
    congr 1
    have h3 := (h.pos (x p)).ne'
    rw [← mul_right_inj' h3, mul_left_comm, h1, mul_left_comm, hJ]
    ring
  · dsimp only
    rw [smul_smul, smul_smul, hζη, mul_left_comm, hJ]

/-- **The equation in the new coordinates.** -/
theorem IsStretch.equation (h : IsStretch H) {w : EuclideanSpace ℝ ι → ℝ}
    (heq : ∀ ζ : EuclideanSpace ℝ ι → ℝ, IsTest ζ →
      ∫ x, ((1 / 2 : ℝ) • ∑ q, partialDeriv q ζ x • g q x + (w x * ζ x) • f x) = 0)
    {η : EuclideanSpace ℝ ι → ℝ} (hη : IsTest η) :
    ∫ x, (∑ q, ((2 * deriv H (x q) ^ 2)⁻¹ * (partialDeriv q η x -
        deriv (deriv H) (x q) / deriv H (x q) * η x)) • deriv H (x q) • g q (stretchAll H x) +
      (w (stretchAll H x) * η x) • f (stretchAll H x)) = 0 := by
  set b : EuclideanSpace ℝ ι → ℝ := fun x => ∏ q, (deriv H (x q))⁻¹ with hb
  have hbs : ContDiff ℝ ∞ b := contDiff_coordinate_prod h.contDiff_inv _
  have hJ : ∀ x : EuclideanSpace ℝ ι, (∏ q, deriv H (x q)) * b x = 1 := fun x => by
    simp only [hb]
    rw [Finset.prod_inv_distrib,
      mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun q _ => (h.pos _).ne')]
  have hdb : ∀ p x, partialDeriv p b x = -(deriv (deriv H) (x p) / deriv H (x p)) * b x := by
    intro p x
    have h1 : deriv (fun s => (deriv H s)⁻¹) (x p) =
        -deriv (deriv H) (x p) / deriv H (x p) ^ 2 :=
      (((contDiff_infty_iff_deriv.1 h.smooth).2.differentiable (by simp) _).hasDerivAt.fun_inv
        (h.pos _).ne').deriv
    rw [hb, partialDeriv_coordinate_prod h.contDiff_inv, h1]
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ (fun q => (deriv H (x q))⁻¹) (Finset.mem_univ p)]
    have := (h.pos (x p)).ne'
    field_simp
  obtain ⟨ζ, hζ, hζη⟩ := h.exists_test (η := fun x => η x * b x)
    ⟨hη.smooth.mul hbs, hη.compact.mul_right⟩
  have h1 : ∀ p x, deriv H (x p) * partialDeriv p ζ (stretchAll H x) =
      (partialDeriv p η x - deriv (deriv H) (x p) / deriv H (x p) * η x) * b x := fun p x => by
    rw [← h.partialDeriv_comp hζ.smooth, funext hζη,
      partialDeriv_mul (hη.smooth.differentiable (by simp) x) (hbs.differentiable (by simp) x), hdb]
    ring
  have h2 := heq ζ hζ
  rw [← h.integral_stretchAll] at h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h2
  dsimp only
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    have h3 := (h.pos (x p)).ne'
    have h4 := h1 p x
    have h5 : partialDeriv p ζ (stretchAll H x) =
        (partialDeriv p η x - deriv (deriv H) (x p) / deriv H (x p) * η x) * b x /
          deriv H (x p) := by
      rw [← h4, mul_div_cancel_left₀ _ h3]
    rw [h5]
    linear_combination (norm := (field_simp; ring_nf)) -(1 / 2 * (partialDeriv p η x -
      deriv (deriv H) (x p) / deriv H (x p) * η x) / deriv H (x p)) * hJ x
  · rw [smul_smul, hζη]
    congr 1
    linear_combination -(w (stretchAll H x) * η x) * hJ x

end MolecularGround
