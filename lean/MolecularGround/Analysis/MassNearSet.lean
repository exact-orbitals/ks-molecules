module

public import Mathlib

/-!
# Mass near a set

Let `μ` be a finite measure for which the points with `f < r` have the mass `o(r³)`. Then the
integral of the kernel `r² / (f (f² + r²)²)` tends to zero for `r → 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace MolecularGround

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

/-- The kernel is at most an average over the scales between `t` and `2t`. -/
private lemma kernel_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ENNReal.ofReal (r ^ 2 / (t * (t ^ 2 + r ^ 2) ^ 2)) ≤
      ∫⁻ z, {z | t < r * z}.indicator (fun z =>
        ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2 * (1 / (r * z) ^ 3)))) z := by
  set s := t / r with hs
  have hs0 : 0 < s := by positivity
  have hts : t = r * s := by rw [hs]; field_simp
  calc ENNReal.ofReal (r ^ 2 / (t * (t ^ 2 + r ^ 2) ^ 2))
      = ENNReal.ofReal (r ^ 2 / (t * (t ^ 2 + r ^ 2) ^ 2) / s) * volume (Set.Ioo s (2 * s)) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ = ∫⁻ z in Set.Ioo s (2 * s), ENNReal.ofReal (r ^ 2 / (t * (t ^ 2 + r ^ 2) ^ 2) / s) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in Set.Ioo s (2 * s), {z | t < r * z}.indicator (fun z =>
        ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2 * (1 / (r * z) ^ 3)))) z := by
        refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
        have hz0 : 0 < z := hs0.trans hz.1
        rw [Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, hts]
          exact mul_lt_mul_of_pos_left hz.1 hr)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : r ^ 2 / (t * (t ^ 2 + r ^ 2) ^ 2) / s =
            1 / (r ^ 3 * (s ^ 2 * (1 + s ^ 2) ^ 2)) := by
          rw [hts]
          field_simp
          ring
        have h2 : 64 * (z / (1 + z ^ 2) ^ 2 * (1 / (r * z) ^ 3)) =
            1 / (r ^ 3 * (z ^ 2 * (1 + z ^ 2) ^ 2 / 64)) := by
          field_simp
        rw [h1, h2]
        refine one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h3 : z ^ 2 ≤ 4 * s ^ 2 := by nlinarith [hz.1, hz.2]
        have h4 : (1 + z ^ 2) ^ 2 ≤ (4 * (1 + s ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        rw [div_le_iff₀ (by norm_num)]
        calc z ^ 2 * (1 + z ^ 2) ^ 2 ≤ 4 * s ^ 2 * (4 * (1 + s ^ 2)) ^ 2 :=
              mul_le_mul h3 h4 (by positivity) (by positivity)
          _ = s ^ 2 * (1 + s ^ 2) ^ 2 * 64 := by ring
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The integral of the kernel is an average of the ratios of the mass to `r³`. -/
lemma lintegral_kernel_le [SFinite μ] (hf : Measurable f) (h0 : ∀ᵐ x ∂μ, 0 < f x) {r : ℝ}
    (hr : 0 < r) : ∫⁻ x, ENNReal.ofReal (r ^ 2 / (f x * (f x ^ 2 + r ^ 2) ^ 2)) ∂μ ≤
      ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2)) *
        (μ {x | f x < r * z} / ENNReal.ofReal ((r * z) ^ 3)) := by
  have hm : MeasurableSet {q : α × ℝ | f q.1 < r * q.2} :=
    measurableSet_lt (hf.comp measurable_fst) (measurable_const.mul measurable_snd)
  calc _ ≤ ∫⁻ x, ∫⁻ z, {z | f x < r * z}.indicator (fun z =>
          ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2 * (1 / (r * z) ^ 3)))) z ∂volume ∂μ :=
        lintegral_mono_ae (h0.mono fun x hx => kernel_le hr hx)
    _ = ∫⁻ z, ∫⁻ x, {z | f x < r * z}.indicator (fun z =>
          ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2 * (1 / (r * z) ^ 3)))) z ∂μ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (Measurable.indicator (f := fun q : α × ℝ =>
          ENNReal.ofReal (64 * (q.2 / (1 + q.2 ^ 2) ^ 2 * (1 / (r * q.2) ^ 3))))
          (by fun_prop) hm)
    _ = ∫⁻ z, ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2 * (1 / (r * z) ^ 3))) *
          μ {x | f x < r * z} := by
        refine lintegral_congr fun z => ?_
        rw [← lintegral_indicator_const (measurableSet_lt hf measurable_const)]
        rfl
    _ = ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2 * (1 / (r * z) ^ 3))) *
          μ {x | f x < r * z} := by
        refine (setLIntegral_eq_of_support_subset ?_).symm
        intro z hz
        by_contra hz0
        refine hz ?_
        have hz' : r * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.1 hz0)
        have : μ {x | f x < r * z} = 0 := measure_mono_null (fun x (hx : f x < r * z) =>
          not_lt.2 (hx.le.trans hz')) h0
        simp [this]
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), mul_assoc, one_div,
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.div_eq_inv_mul]

/-- **Mass near a set.** -/
theorem tendsto_integral_kernel [IsFiniteMeasure μ] (hf : Measurable f)
    (h0 : ∀ᵐ x ∂μ, 0 < f x)
    (h : Tendsto (fun r => μ.real {x | f x < r} / r ^ 3) (𝓝[>] 0) (𝓝 0)) :
    (∀ᶠ r in 𝓝[>] 0, Integrable (fun x => r ^ 2 / (f x * (f x ^ 2 + r ^ 2) ^ 2)) μ) ∧
      Tendsto (fun r => ∫ x, r ^ 2 / (f x * (f x ^ 2 + r ^ 2) ^ 2) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  -- the ratio is bounded for all `r`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t > 0, μ.real {x | f x < t} / t ^ 3 ≤ M := by
    obtain ⟨δ, hδ, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1
      (h.eventually (gt_mem_nhds zero_lt_one))
    have hδ : 0 < δ := hδ
    refine ⟨max 1 (μ.real Set.univ / δ ^ 3), fun t ht => ?_⟩
    rcases lt_or_ge t δ with h2 | h2
    · exact (h1 ⟨ht, h2⟩ : _ < (1 : ℝ)).le.trans (le_max_left _ _)
    · exact (div_le_div₀ measureReal_nonneg (measureReal_mono (Set.subset_univ _))
        (by positivity) (pow_le_pow_left₀ hδ.le h2 3)).trans (le_max_right _ _)
  have hratio : ∀ t > 0, μ {x | f x < t} / ENNReal.ofReal (t ^ 3) =
      ENNReal.ofReal (μ.real {x | f x < t} / t ^ 3) := fun t ht => by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ofReal_measureReal]
  have hlim : Tendsto (fun r => ∫⁻ x, ENNReal.ofReal (r ^ 2 / (f x * (f x ^ 2 + r ^ 2) ^ 2)) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h := fun r =>
      ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2)) *
        (μ {x | f x < r * z} / ENNReal.ofReal ((r * z) ^ 3))) ?_
      (Eventually.of_forall fun _ => zero_le)
      (eventually_mem_nhdsWithin.mono fun r hr => lintegral_kernel_le hf h0 hr)
    have hmm : ∀ r : ℝ, 0 < r → Measurable fun z => μ {x | f x < r * z} := fun r hr =>
      Monotone.measurable fun z z' hz => measure_mono fun x (hx : f x < r * z) =>
        hx.trans_le (mul_le_mul_of_nonneg_left hz hr.le)
    rw [← lintegral_zero (α := ℝ) (μ := volume.restrict (Set.Ioi 0))]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun z => ENNReal.ofReal (64 * M * (1 + z ^ 2)⁻¹)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have h1 : Measurable fun z : ℝ => ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2)) := by fun_prop
      have h2 : Measurable fun z : ℝ => ENNReal.ofReal ((r * z) ^ 3) := by fun_prop
      exact h1.mul ((hmm r hr).div h2)
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      rw [hratio _ (mul_pos hr hz), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : z / (1 + z ^ 2) ^ 2 ≤ (1 + z ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity), sq (1 + z ^ 2), inv_mul_cancel_left₀ (by positivity)]
        nlinarith [sq_nonneg (z - 1)]
      have h3 := hM _ (mul_pos hr hz)
      have h4 : 0 ≤ μ.real {x | f x < r * z} / (r * z) ^ 3 := by positivity
      calc _ ≤ 64 * (1 + z ^ 2)⁻¹ * M := mul_le_mul (by linarith) h3 h4 (by positivity)
        _ = _ := by ring
    · refine ne_of_lt ?_
      have := ((integrable_inv_one_add_sq.const_mul (64 * M)).integrableOn
        (s := Set.Ioi 0)).lintegral_lt_top
      exact this
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have h2 : Tendsto (fun r => r * z) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun r : ℝ => r * z := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos hr hz
      have h3 := (ENNReal.tendsto_ofReal (h.comp h2))
      rw [ENNReal.ofReal_zero] at h3
      have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (64 * (z / (1 + z ^ 2) ^ 2))) h3
        (.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [hratio _ (mul_pos hr hz)]
      rfl
  have hnn : ∀ r, ∀ᵐ x ∂μ, 0 ≤ r ^ 2 / (f x * (f x ^ 2 + r ^ 2) ^ 2) := fun r =>
    h0.mono fun x hx => by positivity
  have hmeas : ∀ r : ℝ, AEStronglyMeasurable (fun x => r ^ 2 / (f x * (f x ^ 2 + r ^ 2) ^ 2)) μ :=
    fun r => (by fun_prop : Measurable _).aestronglyMeasurable
  constructor
  · filter_upwards [hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with r hr
    exact ⟨hmeas r, (hasFiniteIntegral_iff_ofReal (hnn r)).2 hr⟩
  · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at this
    exact this.congr fun r => (integral_eq_lintegral_of_nonneg_ae (hnn r) (hmeas r)).symm

/-- **Mass near a set**, for a measure with a density `h`. -/
theorem tendsto_integral_kernel_mul {h : α → ℝ} (hh : Integrable h μ) (hh0 : ∀ x, 0 ≤ h x)
    (hf : Measurable f) (h0 : ∀ᵐ x ∂μ, 0 < f x)
    (hlim : Tendsto (fun r => (∫ x in {x | f x < r}, h x ∂μ) / r ^ 3) (𝓝[>] 0) (𝓝 0)) :
    (∀ᶠ r in 𝓝[>] 0, Integrable (fun x => r ^ 2 / (f x * (f x ^ 2 + r ^ 2) ^ 2) * h x) μ) ∧
      Tendsto (fun r => ∫ x, r ^ 2 / (f x * (f x ^ 2 + r ^ 2) ^ 2) * h x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  set ν := μ.withDensity fun x => ENNReal.ofReal (h x) with hν
  have hm : AEMeasurable (fun x => ENNReal.ofReal (h x)) μ := hh.aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (h x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hh.2
  have e1 : ∀ k : α → ℝ, ∀ x, (ENNReal.ofReal (h x)).toReal • k x = k x * h x := fun k x => by
    rw [ENNReal.toReal_ofReal (hh0 x), smul_eq_mul, mul_comm]
  obtain ⟨h1, h2⟩ := tendsto_integral_kernel (μ := ν) hf
    ((withDensity_absolutelyContinuous _ _).ae_le h0) (by
      refine hlim.congr fun r => ?_
      have hs : MeasurableSet {x | f x < r} := measurableSet_lt hf measurable_const
      rw [Measure.real, withDensity_apply _ hs, ← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ hh0) hh.aestronglyMeasurable.restrict])
  refine ⟨h1.mono fun r hr => ?_, h2.congr fun r => ?_⟩
  · have := (integrable_withDensity_iff_integrable_smul₀' hm htop).1 hr
    exact this.congr (ae_of_all _ (e1 _))
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hm htop]
    exact integral_congr_ae (ae_of_all _ (e1 _))

end MolecularGround
