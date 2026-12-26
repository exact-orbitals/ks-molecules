module

public import MolecularGround.Analysis.Smoothing

/-!
# Integration by parts and Hardy's inequality in `H¹`

For `f` in `H¹` with the weak gradient `g` and a smooth function `a`,
`∫ ∂ᵢa |f|² = -2 ∫ a ⟨gᵢ, f⟩` (`HasH1Gradient.integral_partialDeriv_mul_sq`). With the field
`y / (|y|² + ε)` this gives Hardy's inequality `∫ |f|² / |y|² ≤ 4 ∫ |∇f|²`, where `y` is the
position of one electron relative to a fixed point or to another electron (`HasH1Gradient.hardy`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

namespace HasH1Gradient

variable {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F}

/-- Integration by parts against `|f|²`. The coefficient and its derivative are bounded near the
support of `f`. -/
lemma integral_partialDeriv_mul_sq (h : HasH1Gradient f g) {a : EuclideanSpace ℝ ι → ℝ}
    (ha : ContDiff ℝ ∞ a) (i : ι) {C : ℝ}
    (hC : ∀ x ∈ Metric.cthickening 1 (tsupport f), |a x| ≤ C ∧ |partialDeriv i a x| ≤ C) :
    ∫ x, partialDeriv i a x * ‖f x‖ ^ 2 = -(2 * ∫ x, a x * ⟪g i x, f x⟫_ℝ) := by
  obtain ⟨u, hu, h0, h1, -⟩ := h.exists_smoothing
  have ha' := contDiff_partialDeriv ha i
  have l1 := h0.smul ha'.continuous.aestronglyMeasurable fun x hx => (hC x hx).2
  have l2 := (h1 i).smul ha.continuous.aestronglyMeasurable fun x hx => (hC x hx).1
  have l3 := h0.smul ha.continuous.aestronglyMeasurable fun x hx => (hC x hx).1
  have key : ∀ k, ∫ x, ⟪partialDeriv i a x • u k x, u k x⟫_ℝ =
      -(2 * ∫ x, ⟪a x • partialDeriv i (u k) x, u k x⟫_ℝ) := by
    intro k
    have hd := (hu k).differentiable (by simp)
    have had := ha.differentiable (by simp)
    have hp : ∀ x, partialDeriv i (fun y => a y • u k y) x =
        a x • partialDeriv i (u k) x + partialDeriv i a x • u k x :=
      fun x => partialDeriv_smul (had x) (hd x) i
    have i1 := integrable_inner_of_memLp (l1.memLp k) (h0.memLp k)
    have i2 := integrable_inner_of_memLp (l2.memLp k) (h0.memLp k)
    have e : ∀ x, ⟪partialDeriv i (fun y => a y • u k y) x, u k x⟫_ℝ =
        ⟪a x • partialDeriv i (u k) x, u k x⟫_ℝ + ⟪partialDeriv i a x • u k x, u k x⟫_ℝ := by
      intro x
      rw [hp, inner_add_left]
    have e' : ∀ x, ⟪a x • u k x, partialDeriv i (u k) x⟫_ℝ =
        ⟪a x • partialDeriv i (u k) x, u k x⟫_ℝ := by
      intro x
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm]
    have hI := integral_inner_partialDeriv (f := fun y => a y • u k y) (had.smul hd) hd i
      (by simp only [e]; exact i2.add i1) (by simp only [e']; exact i2)
      (integrable_inner_of_memLp (l3.memLp k) (h0.memLp k))
    simp only [e, e'] at hI
    rw [integral_add i2 i1] at hI
    linarith
  have t1 := l1.integral_inner h0
  have t2 := ((l2.integral_inner h0).const_mul 2).neg
  simp only [key] at t1
  have hlim := tendsto_nhds_unique t1 t2
  simpa only [real_inner_smul_left, real_inner_self_eq_norm_sq] using hlim

end HasH1Gradient

/-! ## Functions of a relative position -/

section Relative

variable {ℓ : EuclideanSpace ℝ ι →L[ℝ] R3} {c : R3}

omit [DecidableEq ι] in
lemma hasFDerivAt_normSq_comp {ψ : ℝ → ℝ} {ψ' : ℝ} {x : EuclideanSpace ℝ ι}
    (h : HasDerivAt ψ ψ' (‖ℓ x - c‖ ^ 2)) :
    HasFDerivAt (fun x => ψ (‖ℓ x - c‖ ^ 2)) ((2 * ψ') • (innerSL ℝ (ℓ x - c)).comp ℓ) x := by
  have h1 : HasFDerivAt (fun x => ℓ x - c) ℓ x := ℓ.hasFDerivAt.sub_const c
  have h2 := h.comp_hasFDerivAt x h1.norm_sq
  refine h2.congr_fderiv ?_
  ext v
  simp
  ring

omit [DecidableEq ι] in
lemma contDiff_normSq_sub : ContDiff ℝ ∞ fun x => ‖ℓ x - c‖ ^ 2 :=
  (ℓ.contDiff.sub contDiff_const).norm_sq ℝ

omit [DecidableEq ι] in
/-- The derivative of the inverse of the length `|ℓ x - c|`. -/
lemma hasFDerivAt_norm_inv {x : EuclideanSpace ℝ ι} (hx : ℓ x - c ≠ 0) :
    HasFDerivAt (fun x => ‖ℓ x - c‖⁻¹)
      ((-(‖ℓ x - c‖ ^ 3)⁻¹) • (innerSL ℝ (ℓ x - c)).comp ℓ) x := by
  have h0 : ‖ℓ x - c‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : √(‖ℓ x - c‖ ^ 2) = ‖ℓ x - c‖ := Real.sqrt_sq (norm_nonneg _)
  have h := hasFDerivAt_normSq_comp (ℓ := ℓ) (c := c) (x := x) (ψ := fun t => (√t)⁻¹)
    (((hasDerivAt_id _).sqrt (pow_ne_zero 2 h0)).fun_inv (by simpa [hs] using h0))
  simp only [id, Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  congr 1
  field_simp

/-- `σ a` are coordinates that move the relative position `ℓ x - c` along the axis `a`. -/
def IsRelative (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (σ : Fin 3 → ι) : Prop :=
  ∀ a, ℓ (EuclideanSpace.single (σ a) 1) = EuclideanSpace.single a 1

variable {σ : Fin 3 → ι}

lemma IsRelative.partialDeriv_sub_apply (hσ : IsRelative ℓ σ) (c : R3) (a : Fin 3)
    (x : EuclideanSpace ℝ ι) : partialDeriv (σ a) (fun x => (ℓ x - c) a) x = 1 := by
  have h : HasFDerivAt (fun x => (ℓ x - c) a) ((EuclideanSpace.proj (𝕜 := ℝ) a).comp ℓ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x (ℓ.hasFDerivAt.sub_const c)
  rw [partialDeriv, h.fderiv]
  simp [hσ a]

/-- Configurations with relative position zero form a null set. -/
lemma IsRelative.ae_ne (hσ : IsRelative ℓ σ) (c : R3) :
    ∀ᵐ x : EuclideanSpace ℝ ι, ℓ x - c ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rcases Set.eq_empty_or_nonempty {x | ℓ x - c = 0} with h | ⟨x₀, hx₀⟩
  · rw [h, measure_empty]
  · have hs : {x | ℓ x - c = 0} =
        (AffineSubspace.mk' x₀ (LinearMap.ker ℓ.toLinearMap) : Set _) := by
      ext x
      have hc : ℓ x₀ = c := sub_eq_zero.1 hx₀
      simp [AffineSubspace.mem_mk', sub_eq_zero, hc]
    rw [hs]
    refine Measure.addHaar_affineSubspace volume _ fun htop => ?_
    have h1 : EuclideanSpace.single (σ 0) (1 : ℝ) + x₀ ∈
        AffineSubspace.mk' x₀ (LinearMap.ker ℓ.toLinearMap) := by
      rw [htop]
      exact AffineSubspace.mem_top _ _ _
    have h2 : ℓ (EuclideanSpace.single (σ 0) 1) = 0 := by
      simpa [AffineSubspace.mem_mk'] using h1
    rw [hσ 0] at h2
    simpa using congrArg (fun v : R3 => v 0) h2

/-- The field `y_a / (|y|² + ε)` and its derivative along the axis `a`. -/
private lemma hardyField (hσ : IsRelative ℓ σ) (c : R3) {ε : ℝ} (hε : 0 < ε) (a : Fin 3) :
    ContDiff ℝ ∞ (fun x => (ℓ x - c) a * (‖ℓ x - c‖ ^ 2 + ε)⁻¹) ∧
    ∀ x, partialDeriv (σ a) (fun x => (ℓ x - c) a * (‖ℓ x - c‖ ^ 2 + ε)⁻¹) x =
      (‖ℓ x - c‖ ^ 2 + ε)⁻¹ - 2 * ((ℓ x - c) a * (‖ℓ x - c‖ ^ 2 + ε)⁻¹) ^ 2 := by
  have hpos : ∀ x, ‖ℓ x - c‖ ^ 2 + ε ≠ 0 := fun x => by positivity
  have hc : ContDiff ℝ ∞ fun x => (ℓ x - c) a :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (ℓ.contDiff.sub contDiff_const)
  have hs : ContDiff ℝ ∞ fun x => (‖ℓ x - c‖ ^ 2 + ε)⁻¹ :=
    (contDiff_normSq_sub.add contDiff_const).inv hpos
  refine ⟨hc.mul hs, fun x => ?_⟩
  rw [partialDeriv_mul (hc.differentiable (by simp) x) (hs.differentiable (by simp) x)]
  have h1 := hσ.partialDeriv_sub_apply c a x
  have h2 : partialDeriv (σ a) (fun x => (‖ℓ x - c‖ ^ 2 + ε)⁻¹) x =
      -2 * (ℓ x - c) a * ((‖ℓ x - c‖ ^ 2 + ε)⁻¹) ^ 2 := by
    have h := hasFDerivAt_normSq_comp (ℓ := ℓ) (c := c) (x := x) (ψ := fun t => (t + ε)⁻¹)
      (((hasDerivAt_id _).add_const ε).fun_inv (hpos x))
    rw [partialDeriv, h.fderiv]
    simp [hσ a, EuclideanSpace.inner_single_right]
    ring
  rw [h1, h2]
  ring

end Relative

namespace HasH1Gradient

variable {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F}
  {ℓ : EuclideanSpace ℝ ι →L[ℝ] R3} {σ : Fin 3 → ι}

/-- Integration by parts with the field `y_a / (|y|² + ε)`. -/
lemma hardyField_identity (h : HasH1Gradient f g) (hσ : IsRelative ℓ σ) (c : R3) {ε : ℝ}
    (hε : 0 < ε) :
    Integrable (fun x => (‖ℓ x - c‖ ^ 2 + ε)⁻¹ * ‖f x‖ ^ 2) ∧
    Integrable (fun x => (3 * (‖ℓ x - c‖ ^ 2 + ε)⁻¹ -
      2 * ‖ℓ x - c‖ ^ 2 * ((‖ℓ x - c‖ ^ 2 + ε)⁻¹) ^ 2) * ‖f x‖ ^ 2) ∧
    (∀ a, Integrable fun x =>
      -(2 * ((ℓ x - c) a * (‖ℓ x - c‖ ^ 2 + ε)⁻¹ * ⟪g (σ a) x, f x⟫_ℝ))) ∧
    ∫ x, (3 * (‖ℓ x - c‖ ^ 2 + ε)⁻¹ -
      2 * ‖ℓ x - c‖ ^ 2 * ((‖ℓ x - c‖ ^ 2 + ε)⁻¹) ^ 2) * ‖f x‖ ^ 2 =
      ∫ x, ∑ a, -(2 * ((ℓ x - c) a * (‖ℓ x - c‖ ^ 2 + ε)⁻¹ * ⟪g (σ a) x, f x⟫_ℝ)) := by
  set s : EuclideanSpace ℝ ι → ℝ := fun x => (‖ℓ x - c‖ ^ 2 + ε)⁻¹ with hs
  set G : Fin 3 → EuclideanSpace ℝ ι → ℝ := fun a x => (ℓ x - c) a * s x with hG
  have hs0 : ∀ x, 0 < s x := fun x => by simp only [hs]; positivity
  have hsε : ∀ x, s x ≤ ε⁻¹ := fun x =>
    inv_anti₀ hε (by linarith [sq_nonneg ‖ℓ x - c‖])
  have hsum : ∀ x, ∑ a, G a x ^ 2 = ‖ℓ x - c‖ ^ 2 * s x ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by simp [hG, mul_pow]
  have hsum_le : ∀ x, ∑ a, G a x ^ 2 ≤ s x := by
    intro x
    rw [hsum]
    have h1 : (‖ℓ x - c‖ ^ 2 + ε) * s x = 1 := mul_inv_cancel₀ (by positivity)
    nlinarith [hs0 x, mul_pos hε (hs0 x)]
  have hGs : ∀ a x, G a x ^ 2 ≤ s x := fun a x =>
    (Finset.single_le_sum (f := fun a => G a x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans (hsum_le x)
  have hbound : ∀ a x, |G a x| ≤ 1 + 3 * ε⁻¹ ∧ |partialDeriv (σ a) (G a) x| ≤ 1 + 3 * ε⁻¹ := by
    intro a x
    have hε' : 0 < ε⁻¹ := inv_pos.2 hε
    constructor
    · refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith [hGs a x, hsε x]
    · rw [(hardyField hσ c hε a).2 x, abs_le]
      constructor <;> nlinarith [hGs a x, hsε x, hs0 x, sq_nonneg (G a x)]
  have hsm : AEStronglyMeasurable s volume :=
    ((contDiff_normSq_sub.continuous.add continuous_const).inv₀ fun x =>
      (inv_pos.1 (hs0 x)).ne').aestronglyMeasurable
  have hf2 : Integrable fun x => ‖f x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm h.memLp.aestronglyMeasurable).1 h.memLp
  have hsf : Integrable fun x => s x * ‖f x‖ ^ 2 :=
    hf2.bdd_mul hsm (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hs0 x).le]; exact hsε x)
  have hGm : ∀ a, ContDiff ℝ ∞ (G a) := fun a => (hardyField hσ c hε a).1
  have hdf : ∀ a, Integrable fun x => partialDeriv (σ a) (G a) x * ‖f x‖ ^ 2 := fun a =>
    hf2.bdd_mul (contDiff_partialDeriv (hGm a) _).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (hbound a x).2)
  have hGf : ∀ a, Integrable fun x => G a x * ⟪g (σ a) x, f x⟫_ℝ := fun a =>
    (integrable_inner_of_memLp (h.memLp_gradient _) h.memLp).bdd_mul
      (hGm a).continuous.aestronglyMeasurable (ae_of_all _ fun x => (hbound a x).1)
  have hGf2 : ∀ a, Integrable fun x => -(2 * (G a x * ⟪g (σ a) x, f x⟫_ℝ)) := fun a =>
    ((hGf a).const_mul 2).neg
  have hid : ∫ x, ∑ a, partialDeriv (σ a) (G a) x * ‖f x‖ ^ 2 =
      ∫ x, ∑ a, -(2 * (G a x * ⟪g (σ a) x, f x⟫_ℝ)) := by
    rw [integral_finsetSum _ fun a _ => hdf a,
      integral_finsetSum _ fun a _ => hGf2 a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h.integral_partialDeriv_mul_sq (hGm a) (σ a) fun x _ => hbound a x, integral_neg,
      integral_const_mul]
  have hdiv : ∀ x, (3 * s x - 2 * ‖ℓ x - c‖ ^ 2 * s x ^ 2) * ‖f x‖ ^ 2 =
      ∑ a, partialDeriv (σ a) (G a) x * ‖f x‖ ^ 2 := by
    intro x
    have h2 : ∀ a, partialDeriv (σ a) (G a) x = s x - 2 * G a x ^ 2 :=
      fun a => (hardyField hσ c hε a).2 x
    rw [← Finset.sum_mul]
    simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  exact ⟨hsf, (integrable_congr (ae_of_all _ hdiv)).2 (integrable_finsetSum _ fun a _ => hdf a),
    hGf2, (integral_congr_ae (ae_of_all _ hdiv)).trans hid⟩

private lemma hardy_regularized (h : HasH1Gradient f g) (hσ : IsRelative ℓ σ) (c : R3) {ε : ℝ}
    (hε : 0 < ε) :
    Integrable (fun x => (‖ℓ x - c‖ ^ 2 + ε)⁻¹ * ‖f x‖ ^ 2) ∧
    ∫ x, (‖ℓ x - c‖ ^ 2 + ε)⁻¹ * ‖f x‖ ^ 2 ≤ 4 * ∑ a, ∫ x, ‖g (σ a) x‖ ^ 2 := by
  obtain ⟨hsf, hdf, hGf2, hid⟩ := h.hardyField_identity hσ c hε
  set s : EuclideanSpace ℝ ι → ℝ := fun x => (‖ℓ x - c‖ ^ 2 + ε)⁻¹ with hs
  set G : Fin 3 → EuclideanSpace ℝ ι → ℝ := fun a x => (ℓ x - c) a * s x with hG
  have hs0 : ∀ x, 0 < s x := fun x => by simp only [hs]; positivity
  have hle : ∀ x, ‖ℓ x - c‖ ^ 2 * s x ^ 2 ≤ s x := by
    intro x
    have h1 : (‖ℓ x - c‖ ^ 2 + ε) * s x = 1 := mul_inv_cancel₀ (by positivity)
    nlinarith [hs0 x, mul_pos hε (hs0 x)]
  have hsum_le : ∀ x, ∑ a, G a x ^ 2 ≤ s x := by
    intro x
    refine le_of_eq_of_le ?_ (hle x)
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by simp [hG, mul_pow]
  have hg2 : ∀ a, Integrable fun x => ‖g (σ a) x‖ ^ 2 := fun a =>
    (memLp_two_iff_integrable_sq_norm (h.memLp_gradient _).aestronglyMeasurable).1
      (h.memLp_gradient _)
  have hle1 : ∫ x, s x * ‖f x‖ ^ 2 ≤
      ∫ x, (3 * s x - 2 * ‖ℓ x - c‖ ^ 2 * s x ^ 2) * ‖f x‖ ^ 2 :=
    integral_mono hsf hdf fun x =>
      mul_le_mul_of_nonneg_right (by linarith [hle x]) (sq_nonneg _)
  have hle2 : ∫ x, ∑ a, -(2 * (G a x * ⟪g (σ a) x, f x⟫_ℝ)) ≤
      ∫ x, (1 / 2 * (s x * ‖f x‖ ^ 2) + ∑ a, 2 * ‖g (σ a) x‖ ^ 2) := by
    refine integral_mono (integrable_finsetSum _ fun a _ => hGf2 a)
      ((hsf.const_mul _).add (integrable_finsetSum _ fun a _ => (hg2 a).const_mul 2)) fun x => ?_
    have h1 : ∀ a, -(2 * (G a x * ⟪g (σ a) x, f x⟫_ℝ)) ≤
        1 / 2 * (G a x ^ 2 * ‖f x‖ ^ 2) + 2 * ‖g (σ a) x‖ ^ 2 := by
      intro a
      have h2 := abs_real_inner_le_norm (g (σ a) x) (f x)
      have h3 : -(G a x * ⟪g (σ a) x, f x⟫_ℝ) ≤ |G a x| * (‖g (σ a) x‖ * ‖f x‖) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      nlinarith [sq_nonneg (|G a x| * ‖f x‖ - 2 * ‖g (σ a) x‖), sq_abs (G a x)]
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right (hsum_le x) (sq_nonneg ‖f x‖)]
  rw [integral_add (hsf.const_mul _) (integrable_finsetSum _ fun a _ => (hg2 a).const_mul 2),
    integral_const_mul, integral_finsetSum _ fun a _ => (hg2 a).const_mul 2] at hle2
  simp only [integral_const_mul, ← Finset.mul_sum] at hle2
  exact ⟨hsf, by linarith⟩

/-- **Hardy's inequality.** `∫ |f|² / |y|² ≤ 4 ∫ |∇f|²`, where `y = ℓ x - c` is a relative position
and the gradient is along the coordinates that move it. -/
theorem hardy (h : HasH1Gradient f g) (hσ : IsRelative ℓ σ) (c : R3) :
    MemLp (fun x => ‖ℓ x - c‖⁻¹ • f x) 2 volume ∧
      ∫ x, ‖‖ℓ x - c‖⁻¹ • f x‖ ^ 2 ≤ 4 * ∑ a, ∫ x, ‖g (σ a) x‖ ^ 2 := by
  set B : ℝ := 4 * ∑ a, ∫ x, ‖g (σ a) x‖ ^ 2 with hB
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let w : ℕ → EuclideanSpace ℝ ι → F := fun k x => √((‖ℓ x - c‖ ^ 2 + ε k)⁻¹) • f x
  have hsq : ∀ k x, ‖w k x‖ ^ 2 = (‖ℓ x - c‖ ^ 2 + ε k)⁻¹ * ‖f x‖ ^ 2 := by
    intro k x
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (inv_nonneg.2 (by have := hε k; positivity))]
  have hpos : ∀ k x, 0 < ‖ℓ x - c‖ ^ 2 + ε k := fun k x =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (hε k)
  have hwm : ∀ k, AEStronglyMeasurable (w k) volume := by
    intro k
    refine AEStronglyMeasurable.smul (Continuous.aestronglyMeasurable ?_)
      h.memLp.aestronglyMeasurable
    exact Real.continuous_sqrt.comp
      ((contDiff_normSq_sub.continuous.add continuous_const).inv₀ fun x => (hpos k x).ne')
  have hw : ∀ k, MemLp (w k) 2 volume := by
    intro k
    rw [memLp_two_iff_integrable_sq_norm (hwm k)]
    simp only [hsq]
    exact (h.hardy_regularized hσ c (hε k)).1
  have hwB : ∀ k, ∫ x, ‖w k x‖ ^ 2 ≤ B := by
    intro k
    simp only [hsq]
    exact (h.hardy_regularized hσ c (hε k)).2
  have hlim : ∀ᵐ x, Tendsto (fun k => w k x) atTop (𝓝 (‖ℓ x - c‖⁻¹ • f x)) := by
    filter_upwards [hσ.ae_ne c] with x hx
    refine Tendsto.smul_const ?_ (f x)
    have h1 : Tendsto (fun k => ‖ℓ x - c‖ ^ 2 + ε k) atTop (𝓝 (‖ℓ x - c‖ ^ 2)) := by
      simpa using hεt.const_add (‖ℓ x - c‖ ^ 2)
    have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.inv₀ (by positivity))
    simpa [Function.comp_def, Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)] using h2
  exact memLp_of_tendsto hw hlim hwB

end HasH1Gradient

end MolecularGround
