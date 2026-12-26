module

public import Mathlib

/-!
# Limits in `L²` of functions supported in a fixed set

`L2Limit K u f` says that `u k → f` in `L²` and that all these functions vanish outside `K`. Sums
and products with coefficients that are bounded on `K` respect such limits, and integrals of inner
products converge. `memLp_of_tendsto` is Fatou's lemma in `L²`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

variable {α F : Type*} [MeasureSpace α] [NormedAddCommGroup F]

/-- `u k → f` in `L²`, and all these functions vanish outside `K`. -/
structure L2Limit (K : Set α) (u : ℕ → α → F) (f : α → F) : Prop where
  memLp : ∀ k, MemLp (u k) 2 volume
  memLp_limit : MemLp f 2 volume
  tendsto : Tendsto (fun k => eLpNorm (u k - f) 2 volume) atTop (𝓝 0)
  eq_zero : ∀ k, ∀ x ∉ K, u k x = 0
  limit_eq_zero : ∀ᵐ x, x ∉ K → f x = 0

namespace L2Limit

variable {K : Set α} {u w : ℕ → α → F} {f g : α → F}

lemma zero : L2Limit K (fun _ _ => (0 : F)) fun _ => 0 where
  memLp _ := MemLp.zero'
  memLp_limit := MemLp.zero'
  tendsto := by
    simp
  eq_zero _ _ _ := rfl
  limit_eq_zero := by simp

lemma add (h : L2Limit K u f) (h' : L2Limit K w g) :
    L2Limit K (fun k x => u k x + w k x) fun x => f x + g x where
  memLp k := (h.memLp k).add (h'.memLp k)
  memLp_limit := h.memLp_limit.add h'.memLp_limit
  tendsto := by
    have h0 := h.tendsto.add h'.tendsto
    rw [add_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) ?_
    intro k
    have h1 : ((fun x => u k x + w k x) - fun x => f x + g x) = (u k - f) + (w k - g) := by
      ext x
      simp only [Pi.sub_apply, Pi.add_apply]
      abel
    simp only [h1]
    exact eLpNorm_add_le (by norm_num)
  eq_zero k x hx := by simp [h.eq_zero k x hx, h'.eq_zero k x hx]
  limit_eq_zero := by
    filter_upwards [h.limit_eq_zero, h'.limit_eq_zero] with x h1 h2 hx
    simp [h1 hx, h2 hx]

lemma sum {ι : Type*} {s : Finset ι} {u : ι → ℕ → α → F} {f : ι → α → F}
    (h : ∀ i ∈ s, L2Limit K (u i) (f i)) :
    L2Limit K (fun k x => ∑ i ∈ s, u i k x) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [NormedSpace ℝ F]

/-- A coefficient that is bounded on `K` respects the limit. -/
lemma smul {a : α → ℝ} (ha : AEStronglyMeasurable a volume) {C : ℝ} (hC : ∀ x ∈ K, |a x| ≤ C)
    (h : L2Limit K u f) : L2Limit K (fun k x => a x • u k x) fun x => a x • f x := by
  have hb : ∀ {v : α → F}, (∀ᵐ x, x ∉ K → v x = 0) → ∀ᵐ x, ‖a x • v x‖ ≤ C * ‖v x‖ := by
    intro v hv
    filter_upwards [hv] with x hx
    by_cases hK : x ∈ K
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x hK) (norm_nonneg _)
    · simp [hx hK]
  have hu : ∀ k, ∀ᵐ x, x ∉ K → u k x = 0 := fun k => ae_of_all _ (h.eq_zero k)
  refine ⟨fun k => (h.memLp k).of_le_mul (ha.smul (h.memLp k).aestronglyMeasurable) (hb (hu k)),
    h.memLp_limit.of_le_mul (ha.smul h.memLp_limit.aestronglyMeasurable) (hb h.limit_eq_zero),
    ?_, fun k x hx => by simp [h.eq_zero k x hx], ?_⟩
  · have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h.tendsto
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) ?_
    intro k
    have h1 : ∀ᵐ x, x ∉ K → (u k - f) x = 0 := by
      filter_upwards [h.limit_eq_zero] with x hx hK
      simp [h.eq_zero k x hK, hx hK]
    have h2 : (fun x => a x • u k x) - (fun x => a x • f x) = fun x => a x • (u k - f) x := by
      ext x
      simp [smul_sub]
    simp only [h2]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (ha.smul ((h.memLp k).sub h.memLp_limit).aestronglyMeasurable) (hb h1) _
  · filter_upwards [h.limit_eq_zero] with x hx hK
    simp [hx hK]

/-- A continuous coefficient respects the limit if `K` is compact. -/
lemma smul_continuous [TopologicalSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopologyEither α ℝ] (hK : IsCompact K) {a : α → ℝ}
    (ha : Continuous a) (h : L2Limit K u f) :
    L2Limit K (fun k x => a x • u k x) fun x => a x • f x := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  exact h.smul ha.aestronglyMeasurable hC

end L2Limit

/-- The inner product in `L²` of two functions. -/
lemma inner_eq_integral_of_ae {𝕜 α F : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {u v : Lp F 2 μ} {f g : α → F}
    (hu : u =ᵐ[μ] f) (hv : v =ᵐ[μ] g) : ⟪u, v⟫_𝕜 = ∫ x, ⟪f x, g x⟫_𝕜 ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (hu.comp₂ (inner 𝕜) hv)

namespace L2Limit

variable [InnerProductSpace ℝ F] {K : Set α} {u w : ℕ → α → F} {f g : α → F}

lemma integral_inner (h : L2Limit K u f) (h' : L2Limit K w g) :
    Tendsto (fun k => ∫ x, ⟪u k x, w k x⟫_ℝ) atTop (𝓝 (∫ x, ⟪f x, g x⟫_ℝ)) := by
  have hLp : ∀ {u : ℕ → α → F} {f : α → F} (h : L2Limit K u f),
      Tendsto (fun k => (h.memLp k).toLp (u k)) atTop (𝓝 (h.memLp_limit.toLp f)) := by
    intro u f h
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u h.memLp f h.memLp_limit).2 h.tendsto
  have h1 := (hLp h).inner (𝕜 := ℝ) (hLp h')
  simpa only [fun k => inner_eq_integral_of_ae (𝕜 := ℝ) (h.memLp k).coeFn_toLp
    (h'.memLp k).coeFn_toLp, inner_eq_integral_of_ae (𝕜 := ℝ) h.memLp_limit.coeFn_toLp
      h'.memLp_limit.coeFn_toLp] using h1

end L2Limit

/-- The inner product of two functions in `L²` is integrable. -/
lemma integrable_inner_of_memLp [InnerProductSpace ℝ F] {f g : α → F} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable fun x => ⟪f x, g x⟫_ℝ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The same with a continuous coefficient, if one of the functions vanishes outside a compact
set. -/
lemma L2Limit.integrable_mul_inner [InnerProductSpace ℝ F] [TopologicalSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopologyEither α ℝ] {K : Set α} {u : ℕ → α → F}
    {f g : α → F} (h : L2Limit K u f) (hK : IsCompact K) {a : α → ℝ} (ha : Continuous a)
    (hg : MemLp g 2 volume) : Integrable fun x => a x * ⟪f x, g x⟫_ℝ := by
  simpa only [real_inner_smul_left] using
    integrable_inner_of_memLp (h.smul_continuous hK ha).memLp_limit hg

/-- The square of the norm in `L²`. -/
lemma toReal_eLpNorm_sq [InnerProductSpace ℝ F] {μ : Measure α} {f : α → F}
    (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq,
    inner_eq_integral_of_ae hf.coeFn_toLp hf.coeFn_toLp]
  simp only [real_inner_self_eq_norm_sq]

/-- A pointwise limit of functions that are bounded in `L²`. -/
lemma memLp_of_tendsto [InnerProductSpace ℝ F] {u : ℕ → α → F} {v : α → F}
    (hu : ∀ k, MemLp (u k) 2 volume) (h : ∀ᵐ x, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    {B : ℝ} (hB : ∀ k, ∫ x, ‖u k x‖ ^ 2 ≤ B) : MemLp v 2 volume ∧ ∫ x, ‖v x‖ ^ 2 ≤ B := by
  have hB0 : 0 ≤ B := (integral_nonneg fun x => sq_nonneg _).trans (hB 0)
  have h1 : ∀ k, eLpNorm (u k) 2 volume ≤ ENNReal.ofReal √B := by
    intro k
    rw [← ENNReal.ofReal_toReal (hu k).eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    rw [toReal_eLpNorm_sq (hu k)]
    exact hB k
  have h2 : eLpNorm v 2 volume ≤ ENNReal.ofReal √B :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => (hu k).aestronglyMeasurable) _
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hu k).aestronglyMeasurable) h) h).trans
      (liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans (h1 k))
  have hv : MemLp v 2 volume := h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hv, ?_⟩
  rw [← toReal_eLpNorm_sq hv]
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h3
  calc _ ≤ √B ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2
    _ = B := Real.sq_sqrt hB0

end MolecularGround
