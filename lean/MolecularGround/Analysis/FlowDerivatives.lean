module

public import MolecularGround.Analysis.PartialDeriv
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives along a flow from difference quotients

Let `T θ` be a flow that preserves the measure, and let `w` be a function whose difference quotients
of the order `N` along the flow are bounded against a function `b`. Then the integral of `w` against
the derivative of the order `N` of `b` along the flow has the same bound
(`norm_integral_deriv_le_of_differences`).
-/

open MeasureTheory Filter Topology

@[expose] public section

namespace MolecularGround

/-- **The mean value theorem for repeated differences.** -/
lemma exists_fwdDiff_iterate_eq {G : ℕ → ℝ → ℝ} (hG : ∀ j θ, HasDerivAt (G j) (G (j + 1) θ) θ)
    {s : ℝ} (hs : 0 < s) (N : ℕ) (θ : ℝ) :
    ∃ η ∈ Set.Icc θ (θ + N * s), (fwdDiff s)^[N] (G 0) θ = s ^ N * G N η := by
  induction N generalizing G with
  | zero => exact ⟨θ, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨η, hη, h1⟩ := ih (G := fun j => fwdDiff s (G j)) fun j θ =>
      ((hG j (θ + s)).comp_add_const θ s).sub (hG j θ)
    obtain ⟨ξ, hξ, h2⟩ := exists_hasDerivAt_eq_slope (G N) (G (N + 1)) (lt_add_of_pos_right η hs)
      (fun x _ => (hG N x).continuousAt.continuousWithinAt) fun x _ => hG N x
    refine ⟨ξ, ⟨hη.1.trans hξ.1.le, hξ.2.le.trans ?_⟩, ?_⟩
    · push_cast
      linarith [hη.2]
    · rw [Function.iterate_succ_apply, h1, h2, fwdDiff, add_sub_cancel_left, pow_succ]
      field_simp

/-- A derivative is bounded by the difference quotients. -/
lemma norm_deriv_le_of_differences {G : ℕ → ℝ → ℂ}
    (hG : ∀ j θ, HasDerivAt (G j) (G (j + 1) θ) θ) {N : ℕ} {M : ℝ}
    (hM : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖(fwdDiff s)^[N] (G 0) 0‖ ≤ s ^ N * M) : ‖G N 0‖ ≤ M := by
  -- The real part of the product with a number of modulus one.
  obtain ⟨c, hc, hcG⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * G N 0).re = ‖G N 0‖ := by
    by_cases h0 : G N 0 = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · refine ⟨(starRingEnd ℂ) (G N 0) / ‖G N 0‖, ?_, ?_⟩
      · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 h0)]
      · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
        rw [sq, mul_div_assoc, div_self (norm_ne_zero_iff.2 h0), mul_one]
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) c)
  have hL : ∀ z, |L z| ≤ ‖z‖ := fun z => by
    refine (Complex.abs_re_le_norm _).trans ?_
    change ‖c * z‖ ≤ _
    rw [norm_mul, hc, one_mul]
  have h1 : ∀ j θ, HasDerivAt (fun θ => L (G j θ)) (L (G (j + 1) θ)) θ := fun j θ =>
    L.hasFDerivAt.comp_hasDerivAt θ (hG j θ)
  have h2 : ∀ (s : ℝ) (k : ℕ) (F : ℝ → ℂ) (θ : ℝ),
      (fwdDiff s)^[k] (fun θ => L (F θ)) θ = L ((fwdDiff s)^[k] F θ) := fun s k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro F θ
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      exact congrArg (fun f => (fwdDiff s)^[k] f θ) (funext fun θ => (map_sub L _ _).symm)
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ η ∈ Set.Icc (0 : ℝ) (N * s), L (G N η) ≤ M := by
    filter_upwards [hM, self_mem_nhdsWithin] with s hs hs0
    obtain ⟨η, hη, h4⟩ := exists_fwdDiff_iterate_eq h1 hs0 N 0
    rw [zero_add] at hη
    refine ⟨η, hη, ?_⟩
    rw [h2] at h4
    have h5 := (le_abs_self _).trans ((hL _).trans hs)
    rw [h4] at h5
    exact le_of_mul_le_mul_left h5 (pow_pos hs0 N)
  have h4 : ContinuousAt (fun θ => L (G N θ)) 0 := (h1 N 0).continuousAt
  have h5 : L (G N 0) = ‖G N 0‖ := hcG
  rw [← h5]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h6⟩ := Metric.continuousAt_iff.1 h4 ε hε
  have h7 : ∀ᶠ s in 𝓝[>] (0 : ℝ), N * s < δ := by
    have h8 : Tendsto (fun s : ℝ => N * s) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_const_mul (N : ℝ)).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h8.eventually_lt_const hδ
  obtain ⟨s, ⟨η, hη, h8⟩, h9⟩ := (h3.and h7).exists
  have h10 := h6 (x := η) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hη.1]
    exact hη.2.trans_lt h9)
  rw [Real.dist_eq, _root_.abs_lt] at h10
  linarith [h10.1]

/-- **Derivatives along a flow.** The functions `b j` are the derivatives of `b 0` along the flow
`T`, and vanish outside of an invariant set `S`. -/
theorem norm_integral_deriv_le_of_differences {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : ℝ → α → α} (hT : ∀ θ, MeasurePreserving (T θ) μ μ) (hT0 : ∀ x, T 0 x = x)
    (hTT : ∀ s t x, T s (T t x) = T (s + t) x) {S : Set α} (hS : MeasurableSet S)
    (hTS : ∀ θ x, T θ x ∈ S ↔ x ∈ S) {w : α → ℂ} (hw : IntegrableOn w S μ) {b : ℕ → α → ℝ}
    (hb : ∀ j, Measurable (b j)) (hbS : ∀ j, ∀ x ∉ S, b j x = 0) {B : ℕ → ℝ}
    (hB : ∀ j x, |b j x| ≤ B j)
    (hbT : ∀ j x θ, HasDerivAt (fun θ => b j (T θ x)) (b (j + 1) (T θ x)) θ) {N : ℕ} {M : ℝ}
    (hM : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖∫ x, b 0 x • (fwdDiff s)^[N] (fun θ => w (T θ x)) 0 ∂μ‖ ≤ s ^ N * M) :
    ‖∫ x, b N x • w x ∂μ‖ ≤ M := by
  -- The integrals along the flow.
  have h1 : ∀ θ x, b 0 (T (-θ) (T θ x)) = b 0 x := fun θ x => by rw [hTT, neg_add_cancel, hT0]
  have i1 : ∀ j θ, Integrable (fun x => b j (T θ x) • w x) μ := fun j θ => by
    have h2 : Integrable (fun x => b j (T θ x) • S.indicator w x) μ :=
      ((integrable_indicator_iff hS).2 hw).bdd_smul (B j)
        ((hb j).comp (hT θ).measurable).aestronglyMeasurable (ae_of_all _ fun x => hB j _)
    refine h2.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, hbS j _ (fun h => hx ((hTS θ x).1 h)), smul_zero,
        zero_smul]
  have h2 : ∀ j θ, HasDerivAt (fun θ => ∫ x, b j (T θ x) • w x ∂μ)
      (∫ x, b (j + 1) (T θ x) • w x ∂μ) θ := fun j θ => by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
      (F := fun θ x => b j (T θ x) • w x) (F' := fun θ x => b (j + 1) (T θ x) • w x) (x₀ := θ)
      (s := Set.univ) (bound := fun x => B (j + 1) * ‖S.indicator w x‖) univ_mem
      (Eventually.of_forall fun θ => (i1 j θ).aestronglyMeasurable) (i1 j θ)
      (i1 (j + 1) θ).aestronglyMeasurable (ae_of_all _ fun x θ _ => ?_)
      (((integrable_indicator_iff hS).2 hw).norm.const_mul _)
      (ae_of_all _ fun x θ _ => (hbT j x θ).smul_const (w x))).2
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, norm_smul]
      exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _)
    · rw [hbS _ _ fun h => hx ((hTS θ x).1 h), zero_smul, norm_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hB _ x)) (norm_nonneg _)
  let G : ℕ → ℝ → ℂ := fun j θ => (-1) ^ j * ∫ x, b j (T (-θ) x) • w x ∂μ
  have h3 : ∀ j θ, HasDerivAt (G j) (G (j + 1) θ) θ := fun j θ => by
    have h4 := ((h2 j (-θ)).scomp θ (hasDerivAt_neg θ)).const_mul ((-1 : ℂ) ^ j)
    refine h4.congr_deriv ?_
    simp only [G, neg_smul, one_smul, pow_succ]
    ring
  -- The flow moved to `w`.
  have h4 : ∀ θ, ∫ x, b 0 (T (-θ) x) • w x ∂μ = ∫ x, b 0 x • w (T θ x) ∂μ := fun θ => by
    have h5 : MeasurableEmbedding (T θ) :=
      (MeasurableEquiv.mk ⟨T θ, T (-θ), fun x => by rw [hTT, neg_add_cancel, hT0],
        fun x => by rw [hTT, add_neg_cancel, hT0]⟩ (hT θ).measurable
          (hT (-θ)).measurable).measurableEmbedding
    rw [← (hT θ).integral_comp h5]
    simp only [h1]
  have i2 : ∀ θ, Integrable (fun x => b 0 x • w (T θ x)) μ := fun θ => by
    have h5 := (hT θ).integrable_comp_of_integrable (i1 0 (-θ))
    refine h5.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, h1]
  have h5 : ∀ (s : ℝ) (k : ℕ) (θ : ℝ),
      Integrable (fun x => b 0 x • (fwdDiff s)^[k] (fun θ => w (T θ x)) θ) μ ∧
        (fwdDiff s)^[k] (G 0) θ = ∫ x, b 0 x • (fwdDiff s)^[k] (fun θ => w (T θ x)) θ ∂μ := by
    intro s k
    induction k with
    | zero =>
      intro θ
      refine ⟨i2 θ, ?_⟩
      simp only [Function.iterate_zero, id, G, pow_zero, one_mul]
      exact h4 θ
    | succ k ih =>
      intro θ
      simp only [Function.iterate_succ_apply', fwdDiff, smul_sub]
      refine ⟨(ih _).1.sub (ih _).1, ?_⟩
      rw [(ih _).2, (ih _).2, ← integral_sub (ih _).1 (ih _).1]
  have h6 := norm_deriv_le_of_differences h3 (N := N) (M := M)
    (hM.mono fun s hs => by rwa [(h5 s N 0).2])
  simp only [G, neg_zero, hT0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h6
  exact h6

end MolecularGround
