module

public import MolecularGround.Analysis.RotationInterpolation
public import MolecularGround.Analysis.WeightedInequality

/-!
# The derivative along rotations from difference quotients

If the difference quotients of a function in `H¹` along the rotations of two coordinates are bounded
in `L²`, then the derivative along these rotations has the same bound
(`HasH1Gradient.eLpNorm_rotationGenerator_le`). Together with the derivative along the radius the
derivatives along the rotations give the whole gradient (`norm_sq_mul_sum_norm_sq`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

section Generator

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {p q : ι}

lemma abs_rotationGenerator_le_of_abs_le {x : EuclideanSpace ℝ ι} {B : ℝ} (h1 : |x p| ≤ B)
    (h2 : |x q| ≤ B) (i : ι) : |rotationGenerator p q x i| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  have h3 : ∀ j : ι, |(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι) i| ≤ 1 := fun j => by
    simpa using PiLp.norm_apply_le (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι) i
  rw [rotationGenerator_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul]
  exact add_le_add ((mul_le_mul h1 (h3 q) (abs_nonneg _) hB).trans (mul_one B).le)
    ((mul_le_mul h2 (h3 p) (abs_nonneg _) hB).trans (mul_one B).le)

/-- **The derivative along rotations.** -/
theorem HasH1Gradient.eLpNorm_rotationGenerator_le (h : p ≠ q) {f : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F} (hf : HasH1Gradient f g) {B : ℝ}
    (hB : ∀ x, f x ≠ 0 → |x p| ≤ B ∧ |x q| ≤ B) {t : ℝ} (ht : 0 < t) {M : ℝ≥0∞}
    (hM : ∀ s ∈ Set.Ioc 0 t, eLpNorm (fun x => s⁻¹ • (f (rotation h s x) - f x)) 2 volume ≤ M) :
    eLpNorm (fun x => ∑ i, rotationGenerator p q x i • g i x) 2 volume ≤ M := by
  obtain ⟨u, hu, h0, h1, -⟩ := hf.exists_smoothing
  set K := Metric.cthickening 1 (tsupport f) with hK
  have hKB : ∀ x ∈ K, |x p| ≤ B + 1 ∧ |x q| ≤ B + 1 := by
    have hc : ∀ j : ι, Continuous fun x : EuclideanSpace ℝ ι => |x j| := fun j =>
      (EuclideanSpace.proj j).continuous.abs
    have h2 : tsupport f ⊆ {x | |x p| ≤ B ∧ |x q| ≤ B} :=
      closure_minimal (fun x hx => hB x hx)
        ((isClosed_le (hc p) continuous_const).inter (isClosed_le (hc q) continuous_const))
    intro x hx
    rw [hK, (isClosed_tsupport f).cthickening_eq_biUnion_closedBall zero_le_one] at hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
    have h3 : ∀ j, |x j - y j| ≤ 1 := fun j =>
      (PiLp.norm_apply_le (x - y) j).trans (by rwa [← dist_eq_norm])
    exact ⟨by linarith [abs_sub_abs_le_abs_sub (x p) (y p), h3 p, (h2 hy).1],
      by linarith [abs_sub_abs_le_abs_sub (x q) (y q), h3 q, (h2 hy).2]⟩
  have hJ : ∀ i, Continuous fun x : EuclideanSpace ℝ ι => rotationGenerator p q x i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (rotationGenerator p q).continuous
  have hG : L2Limit K (fun k x => ∑ i, rotationGenerator p q x i • partialDeriv i (u k) x)
      fun x => ∑ i, rotationGenerator p q x i • g i x :=
    .sum fun i _ => (h1 i).smul (hJ i).aestronglyMeasurable fun x hx =>
      abs_rotationGenerator_le_of_abs_le (hKB x hx).1 (hKB x hx).2 i
  set G := fun x => ∑ i, rotationGenerator p q x i • g i x with hGdef
  set L : ℕ → EuclideanSpace ℝ ι → F := fun k x =>
    ∑ i, rotationGenerator p q x i • partialDeriv i (u k) x with hL
  have hT := fun s => (rotation h s).measurePreserving
  -- The smooth functions.
  have h2 : ∀ k, eLpNorm (L k) 2 volume ≤ eLpNorm (L k - G) 2 volume + M := fun k => by
    have hd : HasH1Gradient (fun x => u k x - f x) fun i x => partialDeriv i (u k) x - g i x :=
      HasH1Gradient.sub ⟨h0.memLp k, fun i => (h1 i).memLp k, hasWeakGradient_of_contDiff (hu k)⟩ hf
    have h3 : ∀ s ∈ Set.Ioc 0 t, eLpNorm (fun x => s⁻¹ • (u k (rotation h s x) - u k x)) 2 volume ≤
        eLpNorm (L k - G) 2 volume + M := fun s hs => by
      have h4 := hd.eLpNorm_rotation_sub_le h s
      have h5 : (fun x => ∑ i, rotationGenerator p q x i • (partialDeriv i (u k) x - g i x)) =
          L k - G := by
        funext x
        simp only [hL, hGdef, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
      rw [h5, abs_of_pos hs.1] at h4
      have h6 : (fun x => s⁻¹ • (u k (rotation h s x) - u k x)) =
          fun x => s⁻¹ • ((u k (rotation h s x) - f (rotation h s x)) - (u k x - f x)) +
            s⁻¹ • (f (rotation h s x) - f x) := by
        funext x
        module
      rw [h6]
      refine (eLpNorm_add_le one_le_two).trans
        (add_le_add ?_ (hM s hs))
      have h7 : eLpNorm (fun x => s⁻¹ • ((u k (rotation h s x) - f (rotation h s x)) -
          (u k x - f x))) 2 volume = ENNReal.ofReal s⁻¹ * eLpNorm (fun x =>
            (u k (rotation h s x) - f (rotation h s x)) - (u k x - f x)) 2 volume := by
        have h8 := eLpNorm_const_smul s⁻¹ (fun x =>
          (u k (rotation h s x) - f (rotation h s x)) - (u k x - f x)) 2 volume
        rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.2 hs.1.le)] at h8
        exact h8
      rw [h7]
      refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.1.le), inv_mul_cancel₀ hs.1.ne',
        ENNReal.ofReal_one, one_mul]
    -- The limit `s → 0`.
    set σ : ℕ → ℝ := fun j => t / (j + 1) with hσ
    have hσ0 : ∀ j, σ j ∈ Set.Ioc 0 t := fun j =>
      ⟨by positivity, div_le_self ht.le (by linarith [j.cast_nonneg (α := ℝ)])⟩
    have hσl : Tendsto σ atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
        simpa [hσ, div_eq_mul_inv] using this,
        Eventually.of_forall fun j => (hσ0 j).1.ne'⟩
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (f := fun j x => (σ j)⁻¹ • (u k (rotation h (σ j) x) - u k x)) (fun j => ?_) (L k)
      (hG.memLp k).aestronglyMeasurable (ae_of_all _ fun x => ?_)).trans ?_
    · exact (((h0.memLp k).comp_measurePreserving (hT _)).sub
        (h0.memLp k)).aestronglyMeasurable.const_smul _
    · have h4 := ((hu k).differentiable (by simp)
        (rotation h 0 x)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotation h x 0)
      rw [rotation_zero, fderiv_apply_eq_sum] at h4
      have h5 := (hasDerivAt_iff_tendsto_slope_zero.1 h4).comp hσl
      refine h5.congr fun j => ?_
      simp only [Function.comp_apply, zero_add, rotation_zero]
    · exact (liminf_le_liminf (Eventually.of_forall fun j => h3 _ (hσ0 j))).trans
        (le_of_eq (liminf_const _))
  -- The limit of the smooth functions.
  have h3 : ∀ k, eLpNorm G 2 volume ≤ eLpNorm (L k - G) 2 volume +
      (eLpNorm (L k - G) 2 volume + M) := fun k => by
    have h4 : G = (L k) - (L k - G) := by simp
    calc eLpNorm G 2 volume = eLpNorm (L k - (L k - G)) 2 volume := by rw [← h4]
      _ ≤ eLpNorm (L k) 2 volume + eLpNorm (L k - G) 2 volume :=
        eLpNorm_sub_le one_le_two
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add_right (h2 k) _
  have h4 := hG.tendsto.add (hG.tendsto.add (tendsto_const_nhds (x := M)))
  rw [zero_add, zero_add] at h4
  exact ge_of_tendsto' h4 h3

end Generator

/-- Lagrange's identity. -/
lemma norm_sq_mul_sum_norm_sq {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (X : EuclideanSpace ℝ ι) (z : ι → F) :
    ‖X‖ ^ 2 * ∑ p, ‖z p‖ ^ 2 =
      ‖∑ p, X p • z p‖ ^ 2 + 1 / 2 * ∑ p, ∑ q, ‖X p • z q - X q • z p‖ ^ 2 := by
  have h1 : ‖∑ p, X p • z p‖ ^ 2 = ∑ p, ∑ q, X p * X q * ⟪z p, z q⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have h2 : ∀ p q, ‖X p • z q - X q • z p‖ ^ 2 = X p ^ 2 * ‖z q‖ ^ 2 + X q ^ 2 * ‖z p‖ ^ 2 -
      2 * (X p * X q * ⟪z p, z q⟫_ℝ) := fun p q => by
    rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm]
    ring
  have h3 : ‖X‖ ^ 2 * ∑ p, ‖z p‖ ^ 2 = ∑ p, ∑ q, X p ^ 2 * ‖z q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul_sum]
  have h4 : ∑ p, ∑ q, X q ^ 2 * ‖z p‖ ^ 2 = ∑ p, ∑ q, X p ^ 2 * ‖z q‖ ^ 2 := Finset.sum_comm
  simp only [h1, h2, h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, h4, ← Finset.mul_sum]
  ring

/-- **The gradient from its parts.** The gradient in the electrons that leave is bounded by the
derivative along the radius and the difference quotients along the rotations. -/
theorem Division.sum_gradient_le {n m q : ℕ} (e : Division n m q) {U : Config n → ℂ}
    {G : Fin n × Fin 3 → Config n → ℂ} (hU : HasH1Gradient U G) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀)
    (hs : ∀ x, U x ≠ 0 → r₀ ≤ ‖e.leaving x‖ ∧ ‖e.leaving x‖ ≤ r₁) {t M N : ℝ} (ht : 0 < t)
    (hM : 0 ≤ M) (htan : ∀ (a b : Fin m × Fin 3) (h : a ≠ b), ∀ s ∈ Set.Ioc 0 t,
      eLpNorm (fun x => s⁻¹ • (U (e.turn h s x) - U x)) 2 volume ≤ ENNReal.ofReal M)
    (hrad : ∫ x, ‖∑ p : Fin m × Fin 3, (e.leaving x p / ‖e.leaving x‖) •
      G (e (.inl p.1), p.2) x‖ ^ 2 ≤ N) :
    r₀ ^ 2 * ∑ p : Fin m × Fin 3, ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2 ≤
      r₁ ^ 2 * N + 1 / 2 * ((Fintype.card (Fin m × Fin 3) : ℝ) ^ 2 * M ^ 2) := by
  set S : Set (Config n) := {x | r₀ ≤ ‖e.leaving x‖ ∧ ‖e.leaving x‖ ≤ r₁} with hS
  have hSc : IsClosed S := (isClosed_le continuous_const e.continuous_leaving.norm).inter
    (isClosed_le e.continuous_leaving.norm continuous_const)
  have hz := ae_weightedGradient_eq_zero (fun _ => 0) hU hSc
    fun x hx => not_imp_comm.1 (hs x) hx
  set g : Fin m × Fin 3 → Config n → ℂ := fun p => G (e (.inl p.1), p.2) with hg
  have hgL : ∀ p, MemLp (g p) 2 volume := fun p => hU.memLp_gradient _
  have hz' : ∀ᵐ x, x ∉ S → ∀ p, g p x = 0 := by
    filter_upwards [hz] with x hx hxS p
    simpa [weightedGradient, partialDeriv] using hx hxS (e (.inl p.1), p.2)
  -- The derivatives along the rotations.
  set T : Fin m × Fin 3 → Fin m × Fin 3 → Config n → ℂ := fun a b x =>
    e.leaving x a • g b x - e.leaving x b • g a x with hT
  have hX : ∀ p, Continuous fun x : Config n => e.leaving x p := fun p =>
    (EuclideanSpace.proj p).continuous.comp e.continuous_leaving
  have hbd : ∀ p, ∀ x ∈ S, |e.leaving x p| ≤ r₁ := fun p x hx =>
    (PiLp.norm_apply_le (e.leaving x) p).trans hx.2
  have hXg : ∀ p p', MemLp (fun x => e.leaving x p • g p' x) 2 volume := fun p p' =>
    ((hgL p').const_smul r₁).mono ((hX p).aestronglyMeasurable.smul
      (hgL p').aestronglyMeasurable) (by
        filter_upwards [hz'] with x hx
        by_cases hxS : x ∈ S
        · rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((hbd p x hxS).trans (le_abs_self _)) (norm_nonneg _)
        · simp [hx hxS])
  have hTL : ∀ a b, MemLp (T a b) 2 volume := fun a b => (hXg a b).sub (hXg b a)
  have hTM : ∀ a b, ∫ x, ‖T a b x‖ ^ 2 ≤ M ^ 2 := fun a b => by
    rcases eq_or_ne a b with rfl | hab
    · simp only [hT, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      positivity
    have h1 := hU.eLpNorm_rotationGenerator_le (e.leavingIndex_injective.ne hab) (B := r₁)
      (fun x hx => ⟨hbd a x (hs x hx), hbd b x (hs x hx)⟩) ht (htan a b hab)
    have h2 : (fun x => ∑ i, rotationGenerator (e.leavingIndex a) (e.leavingIndex b) x i • G i x) =
        T a b := by
      funext x
      simp only [rotationGenerator_apply, PiLp.sub_apply, PiLp.smul_apply, sub_smul, smul_eq_mul,
        Finset.sum_sub_distrib, PiLp.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [h2] at h1
    rw [← toReal_eLpNorm_sq (hTL a b)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hM h1) 2
  -- The derivative along the radius.
  set P : Config n → ℂ := fun x => ∑ p, (e.leaving x p / ‖e.leaving x‖) • g p x with hP
  have hPm : AEStronglyMeasurable P volume := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => ?_
    exact ((hX p).measurable.div e.continuous_leaving.norm.measurable).aestronglyMeasurable.smul
      (hgL p).aestronglyMeasurable
  have hPL : MemLp P 2 volume := by
    refine (memLp_finsetSum Finset.univ fun p _ => (hgL p).norm).mono hPm
      (ae_of_all _ fun x => ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans (le_abs_self _))
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ (PiLp.norm_apply_le (e.leaving x) p) (norm_nonneg _))
  -- The pointwise estimate.
  have main : ∀ᵐ x, r₀ ^ 2 * ∑ p, ‖g p x‖ ^ 2 ≤
      r₁ ^ 2 * ‖P x‖ ^ 2 + 1 / 2 * ∑ a, ∑ b, ‖T a b x‖ ^ 2 := by
    filter_upwards [hz'] with x hx
    have h5 : 0 ≤ 1 / 2 * ∑ a, ∑ b, ‖T a b x‖ ^ 2 := by positivity
    by_cases hxS : x ∈ S
    swap
    · simp only [hx hxS, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero]
      positivity
    have h3 : 0 ≤ ∑ p, ‖g p x‖ ^ 2 := by positivity
    have h4 := norm_sq_mul_sum_norm_sq (e.leaving x) fun p => g p x
    have h6 : ‖∑ p, e.leaving x p • g p x‖ ^ 2 ≤ r₁ ^ 2 * ‖P x‖ ^ 2 := by
      rcases eq_or_ne (e.leaving x) 0 with h0' | h0'
      · simp only [h0', PiLp.zero_apply, zero_smul, Finset.sum_const_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      have h7 : ∑ p, e.leaving x p • g p x = ‖e.leaving x‖ • P x := by
        rw [hP, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h0')]
      rw [h7, norm_smul, norm_norm, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxS.2 2) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hxS.1 2) h3).trans ?_
    rw [h4]
    exact add_le_add_left h6 _
  have i1 := fun p => (hgL p).integrable_norm_pow two_ne_zero
  have i2 := hPL.integrable_norm_pow two_ne_zero
  have i3 := fun a b => (hTL a b).integrable_norm_pow two_ne_zero
  have i4 : Integrable fun x => ∑ a, ∑ b, ‖T a b x‖ ^ 2 :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i3 a b
  have h8 := integral_mono_ae ((integrable_finsetSum _ fun p _ => i1 p).const_mul (r₀ ^ 2))
    ((i2.const_mul (r₁ ^ 2)).add (i4.const_mul (1 / 2))) main
  rw [integral_const_mul, integral_finsetSum _ fun p _ => i1 p] at h8
  refine h8.trans ?_
  have h9 : ∫ x, (r₁ ^ 2 * ‖P x‖ ^ 2 + 1 / 2 * ∑ a, ∑ b, ‖T a b x‖ ^ 2) =
      r₁ ^ 2 * (∫ x, ‖P x‖ ^ 2) + 1 / 2 * ∑ a, ∑ b, ∫ x, ‖T a b x‖ ^ 2 := by
    rw [integral_add (i2.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i3 a b]
    congr 2
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => i3 a b
  refine (le_of_eq h9).trans (add_le_add (mul_le_mul_of_nonneg_left hrad (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hTM a b).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end MolecularGround
