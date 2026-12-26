module

public import MolecularGround.Analysis.Cutoffs
public import MolecularGround.Analysis.Waves
public import MolecularGround.Analysis.Orders
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Smooth limits

Let `A` be the limit of the functionals `a ↦ ∫ a Gₙ` on the test functions on `𝒞`. If the values of
`A` on the products of a test function with the waves `cos (κ · x + θ)` decay faster than every
power of `κ`, then `A a = ∫ a α` for a smooth function `α` (`exists_smooth_of_waves`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace FourierTransform Real SchwartzMap

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] {𝒞 : Set (EuclideanSpace ℝ ι)}

namespace OpenTest

/-- A test function that is one near a compact set. -/
lemma exists_eq_one (h𝒞 : IsOpen 𝒞) {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hK𝒞 : K ⊆ 𝒞) : ∃ χ : OpenTest 𝒞, (∀ x, χ x ∈ Set.Icc 0 1) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  obtain ⟨ζ, h1, h2, h3, V, h4⟩ := exists_cutoff_eq_one h𝒞 hK hK𝒞
  exact ⟨⟨ζ, mem_of_support h1.smooth h1.compact.isCompact h2 fun x hx =>
    image_eq_zero_of_notMem_tsupport hx⟩, h3, V, h4⟩

/-- The product of a test function with a wave. -/
def mulWave (κ : EuclideanSpace ℝ ι) (θ : ℝ) (χ : OpenTest 𝒞) : OpenTest 𝒞 :=
  ⟨fun x => wave κ θ x * χ x, mem_of_support ((contDiff_wave κ θ).mul χ.smooth) χ.isCompact χ.2.2
    fun x hx => by rw [χ.eq_zero x hx, mul_zero]⟩

lemma mulWave_apply (κ : EuclideanSpace ℝ ι) (θ : ℝ) (χ : OpenTest 𝒞) (x : EuclideanSpace ℝ ι) :
    χ.mulWave κ θ x = wave κ θ x * χ x := rfl

end OpenTest

/-- Two smooth functions with the same integrals against the test functions on an open set. -/
lemma eq_of_integral_openTest {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {α β : EuclideanSpace ℝ ι → ℂ} (hα : ContinuousOn α U) (hβ : ContinuousOn β U)
    (h : ∀ a : OpenTest U, ∫ x, a x • α x = ∫ x, a x • β x) : ∀ x ∈ U, α x = β x := by
  have h1 : ∀ᵐ x, x ∈ U → α x - β x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hα.sub hβ).locallyIntegrableOn hU.measurableSet) fun g hg hgc hgU => ?_
    let a : OpenTest U := ⟨g, ⟨hg, hgc⟩, hgU⟩
    simp only [smul_sub]
    exact (integral_sub (a.integrable_smul hU hα) (a.integrable_smul hU hβ)).trans
      (sub_eq_zero.2 (h a))
  exact fun x hx => Measure.eqOn_open_of_ae_eq (μ := volume)
    ((ae_restrict_iff' hU.measurableSet).2 (h1.mono fun x hx hxU => sub_eq_zero.1 (hx hxU)))
      hU hα hβ hx

section Limits

variable {A : OpenTest 𝒞 → ℂ} {G : ℕ → EuclideanSpace ℝ ι → ℂ} {r : ℕ → ℝ}

/-- The limit is a smooth function where a test function `χ` is one. -/
lemma exists_smooth_of_waves_of_eq_one (hG : ∀ n (a : OpenTest 𝒞), Integrable fun x => a x • G n x)
    (hA : ∀ a, Tendsto (fun n => ∫ x, a x • G n x) atTop (𝓝 (A a))) (hr : Tendsto r atTop (𝓝 0))
    (χ : OpenTest 𝒞) {k : ℕ} {C : ℝ} (hw : ∀ n κ θ,
      ‖(∫ x, χ.mulWave κ θ x • G n x) - A (χ.mulWave κ θ)‖ ≤ C * (1 + ‖κ‖) ^ k * r n)
    (hd : ∀ N : ℕ, ∃ C, ∀ κ θ, ‖κ‖ ^ N * ‖A (χ.mulWave κ θ)‖ ≤ C) :
    ∃ α : EuclideanSpace ℝ ι → ℂ, ContDiff ℝ ∞ α ∧
      ∀ a : OpenTest 𝒞, (∀ x, a x ≠ 0 → χ x = 1) → A a = ∫ x, a x • α x := by
  -- The Fourier transform of the limit.
  set g : EuclideanSpace ℝ ι → ℂ := fun κ =>
    A (χ.mulWave ((2 * π) • κ) 0) + A (χ.mulWave ((2 * π) • κ) (π / 2)) * Complex.I with hg
  set F : ℕ → EuclideanSpace ℝ ι → ℂ := fun n x => χ x • G n x with hF
  have iF : ∀ n, Integrable (F n) := fun n => hG n χ
  have hFw : ∀ n κ, 𝓕 (F n) κ = (∫ x, χ.mulWave ((2 * π) • κ) 0 x • G n x) +
      (∫ x, χ.mulWave ((2 * π) • κ) (π / 2) x • G n x) * Complex.I := fun n κ => by
    rw [fourier_eq_waves (iF n)]
    simp only [hF, OpenTest.mulWave_apply, smul_smul]
  have cF : ∀ n, Continuous (𝓕 (F n)) := fun n => VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner (iF n)
  have h1 : ∀ n κ, ‖𝓕 (F n) κ - g κ‖ ≤ 2 * C * (1 + 2 * π * ‖κ‖) ^ k * r n := fun n κ => by
    have h2 := hw n ((2 * π) • κ) 0
    have h3 := hw n ((2 * π) • κ) (π / 2)
    rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le] at h2 h3
    rw [hFw, hg, add_sub_add_comm, ← sub_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one]
    linarith
  have h2 : ∀ κ, Tendsto (fun n => 𝓕 (F n) κ) atTop (𝓝 (g κ)) := fun κ => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => h1 n κ) ?_)
    simpa using hr.const_mul (2 * C * (1 + 2 * π * ‖κ‖) ^ k)
  have hgm : AEStronglyMeasurable g volume :=
    (stronglyMeasurable_of_tendsto atTop (fun n => (cF n).stronglyMeasurable)
      (tendsto_pi_nhds.2 h2)).aestronglyMeasurable
  have h3 : ∀ m : ℕ, ∃ C, ∀ κ, ‖κ‖ ^ m * ‖g κ‖ ≤ C := fun m => by
    obtain ⟨C, hC⟩ := hd m
    refine ⟨C + C, fun κ => ?_⟩
    have h4 : ‖κ‖ ≤ ‖(2 * π) • κ‖ := by
      rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
    have h5 : ‖g κ‖ ≤ ‖A (χ.mulWave ((2 * π) • κ) 0)‖ +
        ‖A (χ.mulWave ((2 * π) • κ) (π / 2))‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_I, mul_one]
    calc _ ≤ ‖(2 * π) • κ‖ ^ m * (‖A (χ.mulWave ((2 * π) • κ) 0)‖ +
          ‖A (χ.mulWave ((2 * π) • κ) (π / 2))‖) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h4 m) h5 (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (hC _ _) (hC _ _)
  have h4 := integrable_pow_mul_norm hgm h3
  have ig : Integrable g := (integrable_norm_iff hgm).1 (by simpa using h4 0)
  refine ⟨𝓕⁻ g, ?_, fun a ha => ?_⟩
  · have h5 : 𝓕⁻ g = fun x => 𝓕 g (-x) := funext fun x => Real.fourierInv_eq_fourier_neg g x
    rw [h5]
    exact (Real.contDiff_fourier fun m _ => h4 m).comp contDiff_neg
  -- The test function is the Fourier transform of a function `ψ`.
  let φ : 𝓢(EuclideanSpace ℝ ι, ℂ) := HasCompactSupport.toSchwartzMap
    (f := fun x => ((a x : ℝ) : ℂ)) (a.isTest.compact.comp_left (g := ((↑) : ℝ → ℂ))
      Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp a.smooth)
  set ψ : 𝓢(EuclideanSpace ℝ ι, ℂ) := 𝓕⁻ φ with hψ
  have h5 : ∀ {f : EuclideanSpace ℝ ι → ℂ}, Integrable f →
      ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ), ∫ x, (𝓕 u) x * f x = ∫ κ, u κ * 𝓕 f κ := fun hf u => by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ (EuclideanSpace ℝ ι)) Real.continuous_fourierChar continuous_inner
        u.integrable hf
  have h6 : ∀ n, ∫ x, a x • G n x = ∫ κ, ψ κ * 𝓕 (F n) κ := fun n => by
    rw [← h5 (iF n), hψ, FourierTransform.fourier_fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change a x • G n x = ((a x : ℝ) : ℂ) * (χ x • G n x)
    by_cases hx : a x = 0
    · simp [hx]
    · rw [ha x hx, one_smul, Complex.real_smul]
  have iψ : ∀ {f : EuclideanSpace ℝ ι → ℂ} {M : ℝ}, AEStronglyMeasurable f volume →
      (∀ κ, ‖f κ‖ ≤ M) → Integrable fun κ => ψ κ * f κ := fun hf hM =>
    ψ.integrable.mul_bdd hf (ae_of_all _ hM)
  have iG : Integrable fun κ => ψ κ * g κ := by
    obtain ⟨M, hM⟩ := h3 0
    exact iψ hgm fun κ => by simpa using hM κ
  have iFn : ∀ n, Integrable fun κ => ψ κ * 𝓕 (F n) κ := fun n =>
    iψ (cF n).aestronglyMeasurable
      fun κ => VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ κ
  have iP : Integrable fun κ => ‖ψ κ‖ * (2 * C * (1 + 2 * π * ‖κ‖) ^ k) := by
    have h7 : Integrable fun κ => ‖ψ κ‖ * (1 + 2 * π * ‖κ‖) ^ k := by
      refine (((ψ.integrable.norm).add ((ψ.integrable_pow_mul volume k).const_mul
        ((2 * π) ^ k))).const_mul (2 ^ (k - 1))).mono' (by fun_prop) (ae_of_all _ fun κ => ?_)
      have h8 := add_pow_le zero_le_one (by positivity : 0 ≤ 2 * π * ‖κ‖) k
      rw [one_pow, mul_pow] at h8
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h8 (norm_nonneg _)).trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      ring
    refine (h7.const_mul (2 * C)).congr (ae_of_all _ fun κ => ?_)
    ring
  have h7 : Tendsto (fun n => ∫ κ, ψ κ * 𝓕 (F n) κ) atTop (𝓝 (∫ κ, ψ κ * g κ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun n => (∫ κ, ‖ψ κ‖ * (2 * C * (1 + 2 * π * ‖κ‖) ^ k)) * r n) (fun n => ?_) ?_)
    · rw [← integral_sub (iFn n) iG, ← integral_mul_const]
      refine norm_integral_le_of_norm_le (iP.mul_const _) (ae_of_all _ fun κ => ?_)
      rw [← mul_sub, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 n κ) (norm_nonneg _)
    · simpa using hr.const_mul (∫ κ, ‖ψ κ‖ * (2 * C * (1 + 2 * π * ‖κ‖) ^ k))
  have h8 : A a = ∫ κ, ψ κ * g κ :=
    tendsto_nhds_unique (hA a) (by simpa only [h6] using h7)
  have h9 : ∫ κ, ψ κ * g κ = ∫ κ, (𝓕 φ) κ * g (-κ) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun κ => ?_)
    simp only [hψ, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [h8, h9, h5 ig.comp_neg, Real.fourierInv_eq_fourier_comp_neg]
  rfl

/-- **Smooth limits.** -/
theorem exists_smooth_of_waves (h𝒞 : IsOpen 𝒞)
    (hG : ∀ n (a : OpenTest 𝒞), Integrable fun x => a x • G n x)
    (hA : ∀ a, Tendsto (fun n => ∫ x, a x • G n x) atTop (𝓝 (A a))) (hr : Tendsto r atTop (𝓝 0))
    (hw : ∀ χ : OpenTest 𝒞, ∃ (k : ℕ) (C : ℝ), ∀ n κ θ,
      ‖(∫ x, χ.mulWave κ θ x • G n x) - A (χ.mulWave κ θ)‖ ≤ C * (1 + ‖κ‖) ^ k * r n)
    (hd : ∀ (χ : OpenTest 𝒞) (N : ℕ), ∃ C, ∀ κ θ, ‖κ‖ ^ N * ‖A (χ.mulWave κ θ)‖ ≤ C) :
    ∃ α : EuclideanSpace ℝ ι → ℂ, ContDiffOn ℝ ∞ α 𝒞 ∧ ∀ a : OpenTest 𝒞, A a = ∫ x, a x • α x := by
  have h1 : ∀ χ : OpenTest 𝒞, ∃ α : EuclideanSpace ℝ ι → ℂ, ContDiff ℝ ∞ α ∧
      ∀ a : OpenTest 𝒞, (∀ x, a x ≠ 0 → χ x = 1) → A a = ∫ x, a x • α x := fun χ => by
    obtain ⟨k, C, h⟩ := hw χ
    exact exists_smooth_of_waves_of_eq_one hG hA hr χ h (hd χ)
  choose α hα hαA using h1
  -- Two of these functions agree where both test functions are one.
  have h2 : ∀ (χ χ' : OpenTest 𝒞) (U : Set (EuclideanSpace ℝ ι)), IsOpen U → U ⊆ 𝒞 →
      (∀ x ∈ U, χ x = 1) → (∀ x ∈ U, χ' x = 1) → ∀ x ∈ U, α χ x = α χ' x :=
    fun χ χ' U hU hU𝒞 h3 h4 => eq_of_integral_openTest hU (hα χ).continuous.continuousOn
      (hα χ').continuous.continuousOn fun a => by
        let b : OpenTest 𝒞 := ⟨a, a.2.1, a.2.2.trans hU𝒞⟩
        have hb : ∀ x, b x ≠ 0 → x ∈ U := fun x hx => a.2.2 (subset_tsupport _ hx)
        exact (hαA χ b fun x hx => h3 x (hb x hx)).symm.trans
          (hαA χ' b fun x hx => h4 x (hb x hx))
  have h3 : ∀ x ∈ 𝒞, ∃ χ : OpenTest 𝒞, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ 𝒞 ∧ ∀ y ∈ V, χ y = 1 :=
    fun x hx => by
      obtain ⟨χ, -, V, hV, hxV, h4⟩ := OpenTest.exists_eq_one h𝒞 isCompact_singleton
        (Set.singleton_subset_iff.2 hx)
      exact ⟨χ, V ∩ 𝒞, hV.inter h𝒞, ⟨hxV rfl, hx⟩, Set.inter_subset_right, fun y hy => h4 y hy.1⟩
  choose! χ V hV hxV hV𝒞 hχ using h3
  have h4 : ∀ (χ' : OpenTest 𝒞) (U : Set (EuclideanSpace ℝ ι)), IsOpen U →
      (∀ x ∈ U, χ' x = 1) → ∀ x ∈ U ∩ 𝒞, α (χ x) x = α χ' x := fun χ' U hU h5 x hx =>
    h2 _ _ (U ∩ V x) (hU.inter (hV x hx.2)) (fun y hy => hV𝒞 x hx.2 hy.2)
      (fun y hy => hχ x hx.2 y hy.2) (fun y hy => h5 y hy.1) x ⟨hx.1, hxV x hx.2⟩
  refine ⟨fun x => α (χ x) x, fun x hx => ?_, fun a => ?_⟩
  · refine (hα (χ x)).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hV x hx).mem_nhds (hxV x hx))] with y hy hy'
    exact h4 _ _ (hV x hx) (hχ x hx) y ⟨hy', hy⟩
  · obtain ⟨χ', -, U, hU, haU, h5⟩ := OpenTest.exists_eq_one h𝒞 a.isCompact a.2.2
    rw [hαA χ' a fun x hx => h5 x (haU (subset_tsupport _ hx))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport a
    · simp only [h4 χ' U hU h5 x ⟨haU hx, a.2.2 hx⟩]
    · simp only [a.eq_zero x hx, zero_smul]

end Limits

end MolecularGround
