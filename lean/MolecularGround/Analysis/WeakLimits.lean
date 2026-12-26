module

public import MolecularGround.Analysis.Limits
public import MolecularGround.Analysis.SecondOrder
public import MolecularGround.Recenter

/-!
# Weak limits and averages

A bounded sequence in `L²` has a subsequence that converges weakly (`exists_weakLimit`). A sequence
in `H¹` that converges weakly converges in `L²` if its gradients are bounded and one integrable
function bounds the squares of all its values (`l2Limit_of_weak`): the averages against a small
test function converge at every point, and they are near the functions in `L²`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

section Weak

variable {𝕜 F ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [Fintype ι] [Fintype κ]

/-- **Weak limits.** Finitely many bounded sequences in `L²` have weak limits along a common
subsequence, and the norm does not increase in the limit. -/
lemma exists_weakLimit {v : κ → ℕ → EuclideanSpace ℝ ι → F} (hv : ∀ i k, MemLp (v i k) 2 volume)
    {C : ℝ} (hC : ∀ i k, (eLpNorm (v i k) 2 volume).toReal ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : κ → EuclideanSpace ℝ ι → F), StrictMono φ ∧
      (∀ i, MemLp (u i) 2 volume) ∧
      (∀ i (w : EuclideanSpace ℝ ι → ℝ) (h : F), MemLp w 2 volume →
        Tendsto (fun k => ∫ x, ⟪v i (φ k) x, (w x : 𝕜) • h⟫_𝕜) atTop
          (𝓝 (∫ x, ⟪u i x, (w x : 𝕜) • h⟫_𝕜))) ∧
      ∀ (b : ℕ → ℝ) (B : ℝ), (∀ k, ∑ i, ∫ x, ‖v i k x‖ ^ 2 ≤ b k) → Tendsto b atTop (𝓝 B) →
        ∑ i, ∫ x, ‖u i x‖ ^ 2 ≤ B := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let H := PiLp 2 fun _ : κ => Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))
  let V : ℕ → H := fun k => WithLp.toLp 2 fun i => (hv i k).toLp (v i k)
  have hV : ∀ k, ‖V k‖ ≤ √(∑ _i : κ, C ^ 2) := fun k => by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (Lp.norm_toLp (v i k) (hv i k)).trans_le (hC i k)
  obtain ⟨a, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall 𝕜 H 0 (√(∑ _i : κ, C ^ 2))
    (x := fun k => StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 H (V k))) fun k => by
      simpa using hV k
  set u : H := (InnerProductSpace.toDual 𝕜 H).symm (WeakDual.toStrongDual a)
  have h1 : ∀ e : H, Tendsto (fun k => ⟪V (φ k), e⟫_𝕜) atTop (𝓝 ⟪u, e⟫_𝕜) := fun e => by
    have h2 := ((WeakDual.eval_continuous e).tendsto a).comp hlim
    refine h2.trans (le_of_eq (congrArg 𝓝 ?_))
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜)).symm
  refine ⟨φ, fun i => u i, hφ, fun i => Lp.memLp (u i), fun i w h hw => ?_, fun b B hb hB => ?_⟩
  · have hw' : MemLp (fun x => (w x : 𝕜) • h) 2 volume :=
      ((ContinuousLinearMap.toSpanSingleton 𝕜 h).comp_memLp' hw.ofReal :)
    set e : H := WithLp.toLp 2 (Pi.single i (hw'.toLp _))
    have he : ∀ z : H, ⟪z, e⟫_𝕜 = ∫ x, ⟪z i x, (w x : 𝕜) • h⟫_𝕜 := fun z => by
      rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
      exact inner_eq_integral_of_ae .rfl (by simpa only [e, Pi.single_eq_same] using hw'.coeFn_toLp)
    have h2 := h1 e
    simp only [he] at h2
    refine h2.congr fun k => integral_congr_ae ?_
    filter_upwards [(hv i (φ k)).coeFn_toLp] with x hx
    simp only [V, hx]
  · have h2 : ∀ z : H, ‖z‖ ^ 2 = ∑ i, ∫ x, ‖z i x‖ ^ 2 := fun z => by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [@norm_sq_eq_re_inner 𝕜, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      simp only [← norm_sq_eq_re_inner]
    have h3 : ∀ k, ‖V k‖ ^ 2 ≤ b k := fun k => by
      rw [h2]
      refine le_trans (Finset.sum_le_sum fun i _ => (integral_congr_ae ?_).le) (hb k)
      filter_upwards [(hv i k).coeFn_toLp] with x hx
      simp only [V, hx]
    have h4 := (RCLike.continuous_re.tendsto _).comp (h1 u)
    rw [← norm_sq_eq_re_inner] at h4
    have h5 := le_of_tendsto_of_tendsto h4
      (((hB.comp hφ.tendsto_atTop).add_const (‖u‖ ^ 2)).div_const 2) (.of_forall fun k => by
        have h6 := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) (V (φ k)) u)
        have h7 := h3 (φ k)
        simp only [Function.comp_apply]
        nlinarith [sq_nonneg (‖V (φ k)‖ - ‖u‖)])
    rw [← h2]
    linarith

end Weak

section Average

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A nonnegative test function with integral one, supported in the ball of radius `r`. -/
lemma exists_mollifier {r : ℝ} (hr : 0 < r) :
    ∃ ζ : EuclideanSpace ℝ (Fin d) → ℝ, IsTest ζ ∧ ∫ z, ζ z = 1 ∧ ∀ i, ∫ z, |ζ z * z i| ≤ r := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.integral_normed,
    fun i => ?_⟩
  have h1 : ∀ z, |b.normed volume z * z i| ≤ b.normed volume z * r := fun z => by
    rw [abs_mul, abs_of_nonneg (b.nonneg_normed z)]
    by_cases hz : z ∈ Metric.ball 0 r
    · refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed z)
      exact (PiLp.norm_apply_le z i).trans (mem_ball_zero_iff.1 hz).le
    · have h2 : b.normed volume z = 0 :=
        Function.notMem_support.1 (by rwa [b.support_normed_eq])
      simp [h2]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
    (b.integrable_normed.mul_const r) (ae_of_all _ h1)).trans ?_
  rw [integral_mul_const, b.integral_normed, one_mul]

/-- **Weak convergence under one bound.** -/
lemma l2Limit_of_weak {f : ℕ → EuclideanSpace ℝ (Fin d) → F} {u : EuclideanSpace ℝ (Fin d) → F}
    {g : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → F} {v : Fin d → EuclideanSpace ℝ (Fin d) → F}
    (hf : ∀ k, HasH1Gradient (f k) (g k)) (hu : HasH1Gradient u v) {B : ℝ}
    (hB : ∀ k i, ∫ x, ‖g k i x‖ ^ 2 ≤ B) (hB' : ∀ i, ∫ x, ‖v i x‖ ^ 2 ≤ B)
    {D : EuclideanSpace ℝ (Fin d) → ℝ} (hD : Integrable D) (hD0 : ∀ x, 0 ≤ D x)
    (hfD : ∀ k, ∀ᵐ x, ‖f k x‖ ^ 2 ≤ D x)
    (hw : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, IsTest w →
      Tendsto (fun k => ∫ x, w x • f k x) atTop (𝓝 (∫ x, w x • u x))) :
    L2Limit Set.univ f u := by
  refine L2Limit.of_integral_sq_sub (fun k => (hf k).memLp) hu.memLp ?_
  have hB0 : ∀ i : Fin d, 0 ≤ B := fun i => (integral_nonneg fun x => sq_nonneg _).trans (hB' i)
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun k =>
    ha.trans_le (integral_nonneg fun x => sq_nonneg _), fun ε hε => ?_⟩
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, d * (d * (r ^ 2 * B)) < ε / 9 := by
    have h4 : Tendsto (fun r : ℝ => d * (d * (r ^ 2 * B))) (𝓝[>] 0) (𝓝 0) := by
      have h5 : Continuous fun r : ℝ => d * (d * (r ^ 2 * B)) := by fun_prop
      simpa using (h5.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((h4.eventually_lt_const (by positivity)).and self_mem_nhdsWithin).exists.imp
      fun r hr => ⟨hr.2, hr.1⟩
  obtain ⟨ζ, hζ, hζ1, hζr⟩ := exists_mollifier (d := d) hr
  have hζi : Integrable ζ := hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact
  -- the averages are near the functions
  have h1 : ∀ {f : EuclideanSpace ℝ (Fin d) → F} {g : Fin d → EuclideanSpace ℝ (Fin d) → F},
      HasH1Gradient f g → (∀ i, ∫ x, ‖g i x‖ ^ 2 ≤ B) →
      ∫ x, ‖translationAverage ζ id f x - f x‖ ^ 2 ≤ ε / 9 := fun h hg => by
    refine (h.integral_sq_average_sub_le (J := ContinuousLinearMap.id ℝ _) hζ hζ1).trans
      (le_trans ?_ hr'.le)
    rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    refine (Finset.sum_le_card_nsmul Finset.univ _ (r ^ 2 * B) fun i _ => ?_).trans_eq (by simp)
    exact mul_le_mul (pow_le_pow_left₀ (integral_nonneg fun z => abs_nonneg _) (hζr i) 2) (hg i)
      (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _)
  -- the averages converge
  have h2 : L2Limit Set.univ (fun k => translationAverage ζ id (f k))
      (translationAverage ζ id u) := by
    have hD' : MemLp (fun x => √(D x)) 2 volume :=
      (memLp_two_iff_integrable_sq hD.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
        (by simpa only [Real.sq_sqrt (hD0 _)] using hD)
    have h3 := (integrable_shear measurable_id hζi hD').1
    simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hD0 _), id] at h3
    have h4 := h3.integral_prod_right
    have h5 : ∀ x, 0 ≤ (∫ z, |ζ z|) * ∫ z, |ζ z| * D (x + z) := fun x =>
      mul_nonneg (integral_nonneg fun z => abs_nonneg _)
        (integral_nonneg fun z => mul_nonneg (abs_nonneg _) (hD0 _))
    obtain ⟨A, hA⟩ := hζ.smooth.continuous.bounded_above_of_compact_support hζ.compact
    refine L2Limit.of_dominated (B := fun x => √((∫ z, |ζ z|) * ∫ z, |ζ z| * D (x + z))) ?_
      (fun k => (memLp_translationAverage measurable_id hζi (hf k).memLp).1.aestronglyMeasurable)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have h6 := h4.const_mul (∫ z, |ζ z|)
      exact (memLp_two_iff_integrable_sq
        h6.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
        (by simpa only [Real.sq_sqrt (h5 _)] using h6)
    · have h6 : Integrable fun z => |ζ z| * D (x + z) :=
        (hD.comp_add_left x).bdd_mul hζi.abs.aestronglyMeasurable (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_abs]
          exact hA z)
      have h7 : ∀ᵐ z, |ζ z| * ‖f k (x + z)‖ ^ 2 ≤ |ζ z| * D (x + z) := by
        filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae (hfD k)]
          with z hz
        exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      have h8 : AEStronglyMeasurable (fun z => f k (x + z)) volume :=
        (hf k).memLp.aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_add_left volume x)
      have h9 : Integrable fun z => |ζ z| * ‖f k (x + z)‖ ^ 2 :=
        h6.mono' (hζi.abs.aestronglyMeasurable.mul (h8.norm.pow 2)) (h7.mono fun z hz => by
          rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))])
      refine Real.le_sqrt_of_sq_le ((sq_norm_integral_smul_le hζi h8 h9).2.trans ?_)
      exact mul_le_mul_of_nonneg_left (integral_mono_ae h9 h6 h7)
        (integral_nonneg fun z => abs_nonneg _)
    · have h6 : ∀ v : EuclideanSpace ℝ (Fin d) → F,
          translationAverage ζ id v x = ∫ y, ζ (y - x) • v y := fun v => by
        rw [← integral_add_left_eq_self _ x]
        simp [translationAverage]
      simp only [h6]
      refine hw _ ?_
      simpa only [sub_eq_add_neg] using hζ.translate (-x)
  filter_upwards [h2.tendsto_integral_sq_sub.eventually_lt_const (u := ε / 9) (by positivity)]
    with k hk
  have m1 := (h2.memLp k).sub (hf k).memLp
  have m2 := (h2.memLp k).sub h2.memLp_limit
  have m3 := h2.memLp_limit.sub hu.memLp
  have i1 : Integrable fun x => 3 * ‖translationAverage ζ id (f k) x - f k x‖ ^ 2 :=
    (m1.integrable_norm_pow two_ne_zero).const_mul 3
  have i2 : Integrable fun x =>
      3 * ‖translationAverage ζ id (f k) x - translationAverage ζ id u x‖ ^ 2 :=
    (m2.integrable_norm_pow two_ne_zero).const_mul 3
  have i3 : Integrable fun x => 3 * ‖translationAverage ζ id u x - u x‖ ^ 2 :=
    (m3.integrable_norm_pow two_ne_zero).const_mul 3
  have h3 := integral_mono (((hf k).memLp.sub hu.memLp).integrable_norm_pow two_ne_zero)
    ((i1.add i2).add i3) fun x => by
      change ‖f k x - u x‖ ^ 2 ≤ 3 * ‖translationAverage ζ id (f k) x - f k x‖ ^ 2 +
        3 * ‖translationAverage ζ id (f k) x - translationAverage ζ id u x‖ ^ 2 +
        3 * ‖translationAverage ζ id u x - u x‖ ^ 2
      set a := translationAverage ζ id (f k) x
      set b := translationAverage ζ id u x
      have h4 : ‖f k x - u x‖ ≤ ‖a - f k x‖ + ‖a - b‖ + ‖b - u x‖ := by
        rw [← norm_neg (a - f k x)]
        refine (le_of_eq (congrArg norm ?_)).trans norm_add₃_le
        abel
      nlinarith [norm_nonneg (f k x - u x), sq_nonneg (‖a - f k x‖ - ‖a - b‖),
        sq_nonneg (‖a - b‖ - ‖b - u x‖), sq_nonneg (‖a - f k x‖ - ‖b - u x‖)]
  have h4 : ∫ x, (3 * ‖translationAverage ζ id (f k) x - f k x‖ ^ 2 +
      3 * ‖translationAverage ζ id (f k) x - translationAverage ζ id u x‖ ^ 2 +
      3 * ‖translationAverage ζ id u x - u x‖ ^ 2) =
      3 * (∫ x, ‖translationAverage ζ id (f k) x - f k x‖ ^ 2) +
      3 * (∫ x, ‖translationAverage ζ id (f k) x - translationAverage ζ id u x‖ ^ 2) +
      3 * ∫ x, ‖translationAverage ζ id u x - u x‖ ^ 2 := by
    have i4 : Integrable fun x => 3 * ‖translationAverage ζ id (f k) x - f k x‖ ^ 2 +
        3 * ‖translationAverage ζ id (f k) x - translationAverage ζ id u x‖ ^ 2 := i1.add i2
    rw [integral_add i4 i3, integral_add i1 i2]
    simp only [integral_const_mul]
  have h5 := h3.trans_eq h4
  have h6 := h1 (hf k) (hB k)
  have h7 := h1 hu hB'
  simp only [Pi.sub_apply] at h5
  linarith

end Average

end MolecularGround
