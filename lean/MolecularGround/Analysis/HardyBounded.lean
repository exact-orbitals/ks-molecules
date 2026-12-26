module

public import MolecularGround.Analysis.GradientBound

/-!
# Functions that are bounded in Hardy's sense

`IsHardyBounded S f` says that `f` is in `L²` and that the integrals of `|f|² / |x - c|²` are
bounded uniformly in `c ∈ S`. For empty `S` this is `L²`. The class contains `H¹`, by Hardy's
inequality, and the bounded functions in `L²`, and it is stable under multiplication by bounded
functions. If `S` is the whole space, then the integrals of `|f| / |x - c|²` are bounded as well
(`IsHardyBounded.isPotentialBounded`), so a function whose Laplacian is in the class has a bounded
gradient.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

@[expose] public section

namespace MolecularGround

variable {E E₁ E₂ E₃ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {S : Set R3}

/-- `f` is in `L²`, and the integrals of `|f|² / |x - c|²` are bounded uniformly in `c ∈ S`. -/
def IsHardyBounded (S : Set R3) (f : R3 → E) : Prop :=
  MemLp f 2 volume ∧ ∃ B, ∀ c ∈ S, MemLp (fun x => ‖x - c‖⁻¹ • f x) 2 volume ∧
    ∫ x, ‖‖x - c‖⁻¹ • f x‖ ^ 2 ≤ B

/-- A bilinear map of a bounded function and a function in `Lᵖ`. -/
lemma memLp_bilin (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : R3 → E₁} {g : R3 → E₂} {p : ℝ≥0∞}
    (hf : MemLp f ∞ volume) (hg : MemLp g p volume) : MemLp (fun x => B (f x) (g x)) p volume :=
  MemLp.of_bilin (fun a b => B a b) ‖B‖₊ hf hg B.isBoundedBilinearMap.continuous
    (ae_of_all _ fun x => by exact_mod_cast B.le_opNorm₂ (f x) (g x))

omit [NormedSpace ℝ E] in
/-- The bound of a bounded function. -/
lemma exists_norm_le_of_memLp_top {f : R3 → E} (hf : MemLp f ∞ volume) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ x, ‖f x‖ ≤ C := by
  have h1 := hf.eLpNorm_ne_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
  refine ⟨(eLpNormEssSup f volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f)] with x hx
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h1 hx

namespace IsHardyBounded

lemma of_hasH1Gradient {f : R3 → F} {g : Fin 3 → R3 → F} (h : HasH1Gradient f g) :
    IsHardyBounded S f :=
  ⟨h.memLp, _, fun c _ => h.hardy isRelative_id c⟩

lemma add {f g : R3 → E} (hf : IsHardyBounded S f) (hg : IsHardyBounded S g) :
    IsHardyBounded S fun x => f x + g x := by
  obtain ⟨hf, B, hB⟩ := hf
  obtain ⟨hg, B', hB'⟩ := hg
  refine ⟨hf.add hg, 2 * B + 2 * B', fun c hc => ?_⟩
  obtain ⟨m1, h1⟩ := hB c hc
  obtain ⟨m2, h2⟩ := hB' c hc
  have e : (fun x => ‖x - c‖⁻¹ • (f x + g x)) = fun x => ‖x - c‖⁻¹ • f x + ‖x - c‖⁻¹ • g x :=
    funext fun x => smul_add _ _ _
  have m3 : MemLp (fun x => ‖x - c‖⁻¹ • f x + ‖x - c‖⁻¹ • g x) 2 volume := m1.add m2
  have i1 := (m1.integrable_norm_pow two_ne_zero).const_mul 2
  have i2 := (m2.integrable_norm_pow two_ne_zero).const_mul 2
  refine ⟨e ▸ m3, ?_⟩
  simp only [smul_add]
  refine (integral_mono (m3.integrable_norm_pow two_ne_zero) (i1.add i2) fun x => ?_).trans
    ((integral_add i1 i2).trans_le ?_)
  · have := norm_add_le (‖x - c‖⁻¹ • f x) (‖x - c‖⁻¹ • g x)
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (‖x - c‖⁻¹ • f x + ‖x - c‖⁻¹ • g x),
      sq_nonneg (‖‖x - c‖⁻¹ • f x‖ - ‖‖x - c‖⁻¹ • g x‖)]
  · rw [integral_const_mul, integral_const_mul]
    linarith

/-- A bounded function in `L²`. -/
lemma of_memLp_top {f : R3 → E} (hf : MemLp f ∞ volume) (hf2 : MemLp f 2 volume) :
    IsHardyBounded S f := by
  obtain ⟨C, hC, hfC⟩ := exists_norm_le_of_memLp_top hf
  obtain ⟨A, hA⟩ := exists_integral_ball_inv_sq_le
  refine ⟨hf2, C ^ 2 * A + ∫ x, ‖f x‖ ^ 2, fun c _ => ?_⟩
  obtain ⟨i1, h1⟩ := hA c
  have i2 := hf2.integrable_norm_pow two_ne_zero
  have hm : AEStronglyMeasurable (fun x => ‖x - c‖⁻¹ • f x) volume :=
    (by fun_prop : Measurable fun x : R3 => ‖x - c‖⁻¹).aestronglyMeasurable.smul
      hf2.aestronglyMeasurable
  have h2 : ∀ᵐ x, ‖‖x - c‖⁻¹ • f x‖ ^ 2 ≤
      C ^ 2 * (ball c 1).indicator (fun x => (‖x - c‖ ^ 2)⁻¹) x + ‖f x‖ ^ 2 := by
    filter_upwards [hfC] with x hx
    rw [norm_smul, norm_inv, norm_norm, mul_pow, inv_pow]
    have h3 : ‖f x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    by_cases hx1 : x ∈ ball c 1
    · rw [Set.indicator_of_mem hx1, mul_comm]
      have : 0 ≤ (‖x - c‖ ^ 2)⁻¹ := by positivity
      nlinarith [sq_nonneg ‖f x‖]
    · rw [Set.indicator_of_notMem hx1, mul_zero, zero_add]
      rw [mem_ball_iff_norm, not_lt] at hx1
      exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hx1))
  have i3 := (i1.const_mul (C ^ 2)).add i2
  have i4 : Integrable fun x => ‖‖x - c‖⁻¹ • f x‖ ^ 2 :=
    i3.mono' (hm.norm.pow 2) (h2.mono fun x hx => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 i4, (integral_mono_ae i4 i3 h2).trans
    ((integral_add (i1.const_mul (C ^ 2)) i2).trans_le ?_)⟩
  rw [integral_const_mul]
  gcongr

/-- A bilinear map with a bounded function. -/
lemma bilin (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : R3 → E₁} {g : R3 → E₂} (hf : MemLp f ∞ volume)
    (hg : IsHardyBounded S g) : IsHardyBounded S fun x => B (f x) (g x) := by
  obtain ⟨C, hC, hfC⟩ := exists_norm_le_of_memLp_top hf
  obtain ⟨hg, A, hA⟩ := hg
  refine ⟨memLp_bilin B hf hg, (‖B‖ * C) ^ 2 * A, fun c hc => ?_⟩
  obtain ⟨m1, h1⟩ := hA c hc
  have m2 := memLp_bilin B hf m1
  simp only [map_smul] at m2
  refine ⟨m2, (integral_mono_ae (m2.integrable_norm_pow two_ne_zero)
    ((m1.integrable_norm_pow two_ne_zero).const_mul ((‖B‖ * C) ^ 2)) ?_).trans ?_⟩
  · filter_upwards [hfC] with x hx
    rw [← map_smul, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((B.le_opNorm₂ _ _).trans ?_) 2
    gcongr
  · rw [integral_const_mul]
    gcongr

/-- The integrals of `|f| / |x - c|²` are bounded as well. -/
lemma isPotentialBounded {f : R3 → E} (hf : IsHardyBounded Set.univ f) : IsPotentialBounded f := by
  obtain ⟨hf, B, hB⟩ := hf
  obtain ⟨A, hA⟩ := exists_integral_ball_inv_sq_le
  have i0 : Integrable fun x : R3 => (1 + ‖x‖) ^ (-(4 : ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  refine ⟨1 / 2 * A + 1 / 2 * B + 1 / 2 * (∫ x, ‖f x‖ ^ 2) +
    8 * ∫ x : R3, (1 + ‖x‖) ^ (-(4 : ℝ)), fun c => ?_⟩
  obtain ⟨i1, h1⟩ := hA c
  obtain ⟨m2, h2⟩ := hB c trivial
  have i2 := m2.integrable_norm_pow two_ne_zero
  have i3 := hf.integrable_norm_pow two_ne_zero
  have i4 : Integrable fun x : R3 => (1 + ‖x - c‖) ^ (-(4 : ℝ)) := i0.comp_sub_right c
  have h3 : ∀ x, (‖x - c‖ ^ 2)⁻¹ * ‖f x‖ ≤
      1 / 2 * (ball c 1).indicator (fun x => (‖x - c‖ ^ 2)⁻¹) x +
        1 / 2 * ‖‖x - c‖⁻¹ • f x‖ ^ 2 + 1 / 2 * ‖f x‖ ^ 2 +
        8 * (1 + ‖x - c‖) ^ (-(4 : ℝ)) := fun x => by
    have h4 : 0 ≤ (1 + ‖x - c‖) ^ (-(4 : ℝ)) := by positivity
    have h5 : 0 ≤ (‖x - c‖ ^ 2)⁻¹ := by positivity
    rw [norm_smul, norm_inv, norm_norm, mul_pow, inv_pow]
    by_cases hx1 : x ∈ ball c 1
    · rw [Set.indicator_of_mem hx1]
      nlinarith [mul_nonneg h5 (sq_nonneg (‖f x‖ - 1)), sq_nonneg ‖f x‖]
    · rw [Set.indicator_of_notMem hx1]
      rw [mem_ball_iff_norm, not_lt] at hx1
      have h6 : ((‖x - c‖ ^ 2)⁻¹) ^ 2 ≤ 16 * (1 + ‖x - c‖) ^ (-(4 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_pow, ← pow_mul, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc (1 + ‖x - c‖) ^ 4 ≤ (2 * ‖x - c‖) ^ 4 := by gcongr; linarith
          _ = 16 * ‖x - c‖ ^ (2 * 2) := by ring
      nlinarith [sq_nonneg ((‖x - c‖ ^ 2)⁻¹ - ‖f x‖), mul_nonneg h5 (sq_nonneg ‖f x‖)]
  have j1 := i1.const_mul (1 / 2)
  have j2 := i2.const_mul (1 / 2)
  have j3 := i3.const_mul (1 / 2)
  have j4 := i4.const_mul 8
  have j12 : Integrable fun x => 1 / 2 * (ball c 1).indicator (fun x => (‖x - c‖ ^ 2)⁻¹) x +
      1 / 2 * ‖‖x - c‖⁻¹ • f x‖ ^ 2 := j1.add j2
  have j123 : Integrable fun x => 1 / 2 * (ball c 1).indicator (fun x => (‖x - c‖ ^ 2)⁻¹) x +
      1 / 2 * ‖‖x - c‖⁻¹ • f x‖ ^ 2 + 1 / 2 * ‖f x‖ ^ 2 := j12.add j3
  have i5 := j123.add j4
  have i6 : Integrable fun x => (‖x - c‖ ^ 2)⁻¹ * ‖f x‖ :=
    i5.mono' ((by fun_prop : Measurable fun x : R3 => (‖x - c‖ ^ 2)⁻¹).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.norm) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact h3 x)
  refine ⟨i6, (integral_mono i6 i5 h3).trans ?_⟩
  refine (integral_add j123 j4).trans_le ?_
  rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun x : R3 => (1 + ‖x‖) ^ (-(4 : ℝ))) c]
  gcongr

end IsHardyBounded

end MolecularGround
