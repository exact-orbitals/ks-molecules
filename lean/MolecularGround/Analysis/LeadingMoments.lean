module

public import MolecularGround.Analysis.SphereMoments
public import MolecularGround.Analysis.ThresholdLimits

/-!
# The leading coefficients of the moments of an eigenfunction

Let `u` be a function in a level without moments of an order below `N`. Then its moment with the
monomial `ξ^i η^j t^k` and the power `q` has a leading coefficient at `κ^{-(2 + 2i + k + q + N_k)}`
(`tendsto_leadingMoment`). These coefficients satisfy a recursion, and they vanish for
`2j + k < N_k`.
-/

open MeasureTheory Filter Topology Set Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

section Limits

/-- An asymptotic series has a first coefficient. -/
lemma exists_tendsto_of_series {f : ℝ → ℂ} {c : ℕ → ℂ} {e : ℕ}
    (h : ∀ M, ∃ B, ∀ κ : ℝ, 1 ≤ κ → ‖f κ - ∑ n ∈ Finset.range M, c n * (κ⁻¹ : ℝ) ^ (e + n)‖ ≤
      B * κ⁻¹ ^ (e + M)) {E : ℕ}
    (h0 : ∀ E' < E, Tendsto (fun κ : ℝ => (κ : ℂ) ^ E' * f κ) atTop (𝓝 0)) :
    ∃ μ, Tendsto (fun κ : ℝ => (κ : ℂ) ^ E * f κ) atTop (𝓝 μ) := by
  rcases lt_or_ge E e with hE | hE
  · obtain ⟨B, hB⟩ := h 0
    refine ⟨0, squeeze_zero_norm' (a := fun κ => |B| * κ⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul |B|)⟩
    filter_upwards [eventually_ge_atTop 1] with κ hκ
    have hκ0 : 0 < κ := by linarith
    have h1 := hB κ hκ
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, add_zero] at h1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hE
    calc _ ≤ κ ^ E * (|B| * κ⁻¹ ^ (E + d + 1)) := by
          gcongr; exact h1.trans (by gcongr; exact le_abs_self B)
      _ = |B| * κ⁻¹ * ((κ * κ⁻¹) ^ E * κ⁻¹ ^ d) := by ring
      _ ≤ |B| * κ⁻¹ * 1 := by
          gcongr
          rw [mul_inv_cancel₀ hκ0.ne', one_pow, one_mul]
          exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hκ)
      _ = _ := mul_one _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hE
    refine ⟨c n, tendsto_of_series h ?_⟩
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      exact tendsto_nhds_unique (tendsto_of_series h fun m' hm' => ih m' hm' (hm'.trans hm))
        (h0 _ (by omega))

/-- A limit is carried from the derivative to the function. -/
lemma tendsto_of_deriv {f g : ℝ → ℂ} {e : ℕ} (he : 0 < e) {b : ℂ}
    (hf : ∀ κ, 1 ≤ κ → HasDerivAt f (-g κ) κ) (h0 : Tendsto f atTop (𝓝 0))
    (hg : Tendsto (fun κ : ℝ => (κ : ℂ) ^ (e + 1) * g κ) atTop (𝓝 b)) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ e * f κ) atTop (𝓝 (b / e)) := by
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have hinv : ∀ κ : ℝ, 1 ≤ κ → HasDerivAt (fun κ : ℝ => κ⁻¹ ^ e) (-(e * κ⁻¹ ^ (e + 1))) κ :=
    fun κ hκ => by
      refine ((hasDerivAt_inv (by positivity : κ ≠ 0)).pow e).congr_deriv ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt he
      simp only [zero_add, Nat.add_sub_cancel]
      rw [inv_pow]
      push_cast
      ring
  set a : ℝ → ℂ := fun κ => f κ - b / e * (κ⁻¹ ^ e : ℝ)
  have ha : ∀ κ, 1 ≤ κ → HasDerivAt a (-g κ + b * (κ⁻¹ ^ (e + 1) : ℝ)) κ := fun κ hκ => by
    refine ((hf κ hκ).sub (((hinv κ hκ).ofReal_comp).const_mul (b / e : ℂ))).congr_deriv ?_
    have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    push_cast
    field_simp
    ring
  have hpow : Tendsto (fun κ : ℝ => κ⁻¹ ^ e) atTop (𝓝 0) := by
    simpa [he.ne'] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow e
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have h1 := h0.sub (((Complex.continuous_ofReal.tendsto' 0 0 rfl).comp hpow).const_mul
      (b / e : ℂ))
    rw [mul_zero, sub_zero] at h1
    exact h1
  have hone : ∀ (n : ℕ) (κ : ℝ), 1 ≤ κ → κ ^ n * κ⁻¹ ^ n = 1 := fun n κ hκ => by
    rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hg (ε * e / 2) (by positivity)
  obtain ⟨T, hT, h1⟩ := exists_tendsto_of_deriv_le (a := a) (k := max K 1)
    (B := fun κ => ε / 2 * κ⁻¹ ^ e) (B' := fun κ => ε / 2 * (e * κ⁻¹ ^ (e + 1)))
    (fun κ hκ => (ha κ ((le_max_right _ _).trans hκ)).differentiableAt)
    (fun κ hκ => ((hinv κ ((le_max_right _ _).trans hκ)).const_mul (ε / 2)).congr_deriv (by ring))
    (fun κ hκ => by
      have hκ1 : 1 ≤ κ := (le_max_right _ _).trans hκ
      have h2 := (hK κ ((le_max_left _ _).trans hκ)).le
      rw [(ha κ hκ1).deriv]
      have h3 : -g κ + b * (κ⁻¹ ^ (e + 1) : ℝ) =
          -((κ⁻¹ ^ (e + 1) : ℝ) : ℂ) * ((κ : ℂ) ^ (e + 1) * g κ - b) := by
        have h4 : ((κ ^ (e + 1) * κ⁻¹ ^ (e + 1) : ℝ) : ℂ) = 1 := by rw [hone _ _ hκ1]; simp
        push_cast at h4 ⊢
        linear_combination (g κ) * h4
      rw [h3, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]
      calc _ ≤ κ⁻¹ ^ (e + 1) * (ε * e / 2) := by gcongr
        _ = _ := by ring)
    (by simpa using hpow.const_mul (ε / 2))
  obtain rfl := tendsto_nhds_unique hT ha0
  refine ⟨max K 1, fun κ hκ => ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_right _ _).trans hκ.le
  have h2 := h1 κ hκ.le
  rw [zero_sub, norm_neg] at h2
  have h3 : (κ : ℂ) ^ e * f κ - b / e = (κ : ℂ) ^ e * a κ := by
    have h4 : ((κ ^ e * κ⁻¹ ^ e : ℝ) : ℂ) = 1 := by rw [hone _ _ hκ1]; simp
    simp only [a]
    push_cast at h4 ⊢
    linear_combination (b / e) * h4
  rw [dist_eq_norm, h3, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ κ ^ e * (ε / 2 * κ⁻¹ ^ e) := by gcongr
    _ = ε / 2 * (κ ^ e * κ⁻¹ ^ e) := by ring
    _ < ε := by rw [hone _ _ hκ1]; linarith

lemma tendsto_pow_mul_of_le {f : ℝ → ℂ} {E E' : ℕ} (hE : E' < E) {μ : ℂ}
    (h : Tendsto (fun κ : ℝ => (κ : ℂ) ^ E * f κ) atTop (𝓝 μ)) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ E' * f κ) atTop (𝓝 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hE
  have h1 : Tendsto (fun κ : ℝ => ((κ⁻¹ ^ (d + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 rfl).comp
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (d + 1))
  have h2 := h1.mul h
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  have h3 : ((κ ^ (d + 1) * κ⁻¹ ^ (d + 1) : ℝ) : ℂ) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hκ.ne', one_pow]; simp
  push_cast at h3 ⊢
  linear_combination ((κ : ℂ) ^ E' * f κ) * h3

lemma tendsto_pow_mul_isBigO {f : ℝ → ℂ} {E : ℕ} (h : f =O[atTop] fun κ : ℝ => κ ^ (-(E + 1 : ℝ))) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ E * f κ) atTop (𝓝 0) := by
  have h4 : (fun κ : ℝ => (κ : ℂ) ^ E) =O[atTop] fun κ : ℝ => κ ^ (E : ℝ) :=
    IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop 0] with κ hκ
      simp [abs_of_nonneg hκ])
  refine (h4.mul h).trans_tendsto ((tendsto_rpow_neg_atTop one_pos).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  rw [← Real.rpow_add hκ]
  ring_nf

end Limits

variable {𝓕 : Frame} {r Z b : ℝ} {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {mol : Molecule}
  {u : R3 → ℂ}

/-- The exponent `2 + 2i + k + q + N_k` of a moment. -/
def momentExponent (N : ℕ → ℕ) (i k q : ℕ) : ℕ := 2 + 2 * i + k + q + N k

/-- The leading coefficient of a moment. -/
def leadingMoment (𝓕 : Frame) (r : ℝ) (N : ℕ → ℕ) (u : R3 → ℂ) (i j k q : ℕ) : ℂ :=
  limUnder atTop fun κ : ℝ => (κ : ℂ) ^ momentExponent N i k q * moment 𝓕 r u i j k q κ

/-- `u` is in the level `b`, solves its equation near the nucleus at the origin, and has no moments
of an order below `N`. -/
structure IsLevelZero (mol : Molecule) (𝓕 : Frame) (r Z : ℝ) (V : R3 → ℝ) (N : ℕ → ℕ) (b : ℝ)
    (u : R3 → ℂ) : Prop where
  level : IsInLevel mol b u
  solves : SolvesNear Z V r u fun y => b * u y
  vanishes : VanishesBelow 𝓕 r N u

namespace IsLevelZero

variable (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) (h : IsLevelZero mol 𝓕 r Z V N b u)
include h

lemma memLp : MemLp u 2 volume := by
  rcases h.level with rfl | h
  exacts [MemLp.zero, h.memLp]

include hV hN

lemma tendsto_of_lt (i j k q : ℕ) {E : ℕ} (hE : E < momentExponent N i k q) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ E * moment 𝓕 r u i j k q κ) atTop (𝓝 0) := by
  have h1 := moment_isBigO hV hN h.memLp h.solves h.vanishes i j k q
  have h2 : (fun κ : ℝ => (κ : ℂ) ^ E) =O[atTop] fun κ : ℝ => κ ^ (E : ℝ) :=
    IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop 0] with κ hκ
      simp [abs_of_nonneg hκ])
  refine (h2.mul h1).trans_tendsto ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4))
    ((eventually_ge_atTop 0).mono fun κ hκ =>
      mul_nonneg (Real.rpow_nonneg hκ _) (Real.rpow_nonneg hκ _)) ?_
  filter_upwards [eventually_ge_atTop 1] with κ hκ
  rw [← Real.rpow_add (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hκ ?_
  have : (E : ℝ) + 1 ≤ momentExponent N i k q := by exact_mod_cast hE
  simp only [momentExponent, naturalSize] at this ⊢
  push_cast at this
  linarith

/-- **The leading coefficient is a limit.** -/
theorem tendsto_leadingMoment (i j k q : ℕ) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ momentExponent N i k q * moment 𝓕 r u i j k q κ) atTop
      (𝓝 (leadingMoment 𝓕 r N u i j k q)) := by
  obtain ⟨c, hc⟩ := h.level.exists_moment_series (𝓕 := 𝓕) hV.pos i j k q
  exact tendsto_nhds_limUnder (exists_tendsto_of_series hc fun E hE =>
    h.tendsto_of_lt hV hN i j k q hE)

/-- If the leading coefficient vanishes, the next one is a limit. -/
theorem exists_tendsto_next {i j k q : ℕ} (h0 : leadingMoment 𝓕 r N u i j k q = 0) :
    ∃ μ, Tendsto (fun κ : ℝ => (κ : ℂ) ^ (momentExponent N i k q + 1) * moment 𝓕 r u i j k q κ)
      atTop (𝓝 μ) := by
  obtain ⟨c, hc⟩ := h.level.exists_moment_series (𝓕 := 𝓕) hV.pos i j k q
  refine exists_tendsto_of_series hc fun E hE => ?_
  rcases (Nat.lt_succ_iff.1 hE).lt_or_eq with h1 | rfl
  · exact h.tendsto_of_lt hV hN i j k q h1
  · rw [← h0]; exact h.tendsto_leadingMoment hV hN i j k q

lemma tendsto_moment_zero (i j k q : ℕ) : Tendsto (moment 𝓕 r u i j k q) atTop (𝓝 0) := by
  simpa using h.tendsto_of_lt hV hN i j k q (E := 0) (by unfold momentExponent; omega)

theorem leadingMoment_succ (i j k q : ℕ) : leadingMoment 𝓕 r N u i j k (q + 1) =
    momentExponent N i k q * leadingMoment 𝓕 r N u i j k q := by
  have h0 : 0 < momentExponent N i k q := by unfold momentExponent; omega
  have h1 := tendsto_of_deriv h0 (fun κ _ => hasDerivAt_moment hV.pos h.memLp i j k q κ)
    (h.tendsto_moment_zero hV hN i j k q)
    (by
      rw [show momentExponent N i k q + 1 = momentExponent N i k (q + 1) by
        unfold momentExponent; omega]
      exact h.tendsto_leadingMoment hV hN i j k (q + 1))
  rw [tendsto_nhds_unique (h.tendsto_leadingMoment hV hN i j k q) h1, mul_div_cancel₀]
  exact_mod_cast h0.ne'

/-- **The leading coefficient of a product** with a function that has an expansion. -/
theorem tendsto_moment_mul {w : R3 → ℂ} {ω : ℕ → ℕ → ℕ → ℂ} (hw : Measurable w)
    (hwb : ∃ B, ∀ y, ‖w y‖ ≤ B) (hω : HasExpansion 𝓕 r w ω) (i j k q : ℕ) {K : ℕ}
    (hK : momentExponent N i k q ≤ K) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ momentExponent N i k q *
      moment 𝓕 r (fun y => w y * u y) i j k q κ) atTop
      (𝓝 (∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
        if N (k + d) + d = N k then ω 0 b d * leadingMoment 𝓕 r N u i (j + b) (k + d) q
          else 0)) := by
  obtain ⟨C, hC, h1⟩ := exists_moment_expansion hV.pos hw hwb hω K i j k q
  have hK2 : 2 ≤ K := le_trans (by unfold momentExponent; omega) hK
  have hterm : ∀ a b d, Tendsto (fun κ : ℝ => (κ : ℂ) ^ momentExponent N i k q *
      (ω a b d * moment 𝓕 r u (i + a) (j + b) (k + d) q κ)) atTop
      (𝓝 (if a = 0 then (if N (k + d) + d = N k then
        ω 0 b d * leadingMoment 𝓕 r N u i (j + b) (k + d) q else 0) else 0)) := by
    intro a b d
    have hle := hN.le_add k d
    have h2 : (a = 0 ∧ N (k + d) + d = N k) ∨
        momentExponent N i k q < momentExponent N (i + a) (k + d) q := by
      unfold momentExponent; omega
    rcases h2 with ⟨rfl, h3⟩ | h3
    · rw [ite_eq_left rfl, ite_eq_left h3]
      have h4 : momentExponent N i k q = momentExponent N i (k + d) q := by
        unfold momentExponent; omega
      rw [h4]
      exact ((h.tendsto_leadingMoment hV hN i (j + b) (k + d) q).const_mul (ω 0 b d)).congr
        fun κ => by ring_nf
    · have h4 := (h.tendsto_of_lt hV hN (i + a) (j + b) (k + d) q h3).const_mul (ω a b d)
      rw [mul_zero] at h4
      have h5 : (if a = 0 then (if N (k + d) + d = N k then
          ω 0 b d * leadingMoment 𝓕 r N u i (j + b) (k + d) q else 0) else 0) = 0 := by
        split_ifs with h6 h7
        · subst h6; unfold momentExponent at h3; omega
        · rfl
        · rfl
      rw [h5]
      exact h4.congr fun κ => by ring
  have hsum := tendsto_finsetSum (Finset.range K) fun a _ =>
    tendsto_finsetSum (Finset.range K) fun b _ => tendsto_finsetSum (Finset.range K) fun d _ =>
      hterm a b d
  have hrem : Tendsto (fun κ : ℝ => (κ : ℂ) ^ momentExponent N i k q *
      (moment 𝓕 r (fun y => w y * u y) i j k q κ - ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
        ∑ d ∈ Finset.range K, ω a b d * moment 𝓕 r u (i + a) (j + b) (k + d) q κ)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun κ : ℝ => C * l2Norm u * κ ^ (-(1 / 2 : ℝ))) ?_ (by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (C * l2Norm u))
    filter_upwards [eventually_ge_atTop 1] with κ hκ
    have hκ0 : 0 < κ := by linarith
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
    have hl : 0 ≤ l2Norm u := l2Norm_nonneg u
    calc _ ≤ κ ^ momentExponent N i k q *
          (C * l2Norm u * κ ^ (-((q : ℝ) + (i + j + k) + K + 1 / 2))) := by
          gcongr; exact h1 u h.memLp κ hκ0
      _ = C * l2Norm u * (κ ^ (momentExponent N i k q : ℝ) *
          κ ^ (-((q : ℝ) + (i + j + k) + K + 1 / 2))) := by rw [Real.rpow_natCast]; ring
      _ ≤ _ := by
          rw [← Real.rpow_add hκ0]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hκ ?_) (by positivity)
          · have h2 : (momentExponent N i k q : ℝ) ≤ K := by exact_mod_cast hK
            have h3 : (0 : ℝ) ≤ q + (i + j + k) := by positivity
            linarith
  have hall := hsum.add hrem
  rw [add_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega))
    (fun a _ ha => by simp [ha])] at hall
  simp only [ite_true] at hall
  refine hall.congr fun κ => ?_
  simp only [mul_sub, Finset.mul_sum]
  ring

/-- The source of the equation of a moment is small. -/
lemma tendsto_source (i j k : ℕ) {E : ℕ} (hE : E ≤ momentExponent N i k 0) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ E * momentSource 𝓕 r V 0 u (fun y => b * u y) i j k 0 κ)
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hV.bounded
  have hE1 : E < momentExponent N i k 1 := lt_of_le_of_lt hE (by unfold momentExponent; omega)
  have h1 := (h.tendsto_of_lt hV hN i j k 1 hE1).const_mul (b : ℂ)
  have h2 := tendsto_pow_mul_of_le hE1 (h.tendsto_moment_mul hV hN
    (Complex.measurable_ofReal.comp hV.measurable) ⟨B, fun y => by simpa using hB y⟩
    hV.expansion i j k 1 le_rfl)
  have h3 := tendsto_pow_mul_isBigO (cutoffError_isBigO (𝓕 := 𝓕) hV.pos h.memLp i j k 0 (E + 1))
  have h5 := (h1.add h2).add h3
  simp only [mul_zero, add_zero] at h5
  refine h5.congr fun κ => ?_
  have h6 : moment 𝓕 r (fun y => b * u y) i j k 1 κ = b * moment 𝓕 r u i j k 1 κ :=
    moment_const_mul _ _ _ _ _ _
  simp only [momentSource, h6, zero_add, Function.comp_def]
  push_cast
  ring

omit hN in
lemma equation (i j k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (i + j + k + 1) * ((κ : ℂ) * moment 𝓕 r u i j k 0 κ) =
      Z * moment 𝓕 r u i j k 0 κ + 1 / 2 * ((κ : ℂ) ^ 2 * moment 𝓕 r u i j k 1 κ) +
      (2 * i * j * moment 𝓕 r u (i - 1) (j - 1) k 1 κ +
      (k * (k - 1) / 2 * moment 𝓕 r u i j (k - 2) 1 κ +
        momentSource 𝓕 r V 0 u (fun y => b * u y) i j k 0 κ)) := by
  obtain ⟨B, hB⟩ := hV.bounded
  have h1 := h.solves.moment_equation (𝓕 := 𝓕) (κc := 0) hV.pos hV.measurable hB
    h.memLp ((h.memLp.const_mul (b : ℂ)).locallyIntegrable (by norm_num)
      |>.integrableOn_isCompact (isCompact_closedBall _ _)) i j k 0 κ hκ
  push_cast at h1
  linear_combination h1

/-- **The recursion** for the leading coefficients. -/
theorem leadingMoment_recursion (i j k : ℕ) :
    (2 * j + k - N k : ℂ) / 2 * leadingMoment 𝓕 r N u i j k 0 =
      2 * i * j * leadingMoment 𝓕 r N u (i - 1) (j - 1) k 1 +
        k * (k - 1) / 2 * leadingMoment 𝓕 r N u i j (k - 2) 1 := by
  set e := momentExponent N i k 0 with he
  have he1 : e = 1 + 2 * i + k + N k + 1 := by rw [he, momentExponent]; ring
  have h0 := h.tendsto_leadingMoment hV hN i j k 0
  have h1 := h.tendsto_leadingMoment hV hN i j k 1
  have h2 : Tendsto (fun κ : ℝ => (2 * i * j : ℂ) * ((κ : ℂ) ^ (e - 1) *
      moment 𝓕 r u (i - 1) (j - 1) k 1 κ)) atTop
      (𝓝 (2 * i * j * leadingMoment 𝓕 r N u (i - 1) (j - 1) k 1)) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · refine Tendsto.const_mul _ ?_
      rw [show e - 1 = momentExponent N (i - 1) k 1 by rw [he1, momentExponent]; omega]
      exact h.tendsto_leadingMoment hV hN _ _ _ _
  have h3 : Tendsto (fun κ : ℝ => (k * (k - 1) / 2 : ℂ) * ((κ : ℂ) ^ (e - 1) *
      moment 𝓕 r u i j (k - 2) 1 κ)) atTop
      (𝓝 (k * (k - 1) / 2 * leadingMoment 𝓕 r N u i j (k - 2) 1)) := by
    rcases k with _ | _ | k
    · simp
    · simp
    · refine Tendsto.const_mul _ ?_
      have h4 := hN.period k
      rw [show k + 1 + 1 - 2 = k by omega, show e - 1 = momentExponent N i k 1 by
        rw [he1, momentExponent, h4]; omega]
      exact h.tendsto_leadingMoment hV hN _ _ _ _
  have h4 := h.tendsto_source hV hN i j k (E := e - 1) (by omega)
  have h5 := (tendsto_pow_mul_of_le (show e - 1 < e by omega) h0).const_mul (Z : ℂ)
  have h6 := (h5.add (h1.const_mul (1 / 2 : ℂ))).add (h2.add (h3.add h4))
  have h7 := tendsto_nhds_unique (h0.const_mul (i + j + k + 1 : ℂ)) (h6.congr' (by
    filter_upwards [eventually_gt_atTop 0] with κ hκ
    have h8 := h.equation hV i j k hκ
    have h9 : (κ : ℂ) ^ e = (κ : ℂ) ^ (e - 1) * κ := by
      rw [← pow_succ]; congr 1; omega
    have h10 : (κ : ℂ) ^ momentExponent N i k 1 = (κ : ℂ) ^ (e - 1) * (κ : ℂ) ^ 2 := by
      rw [← pow_add]; congr 1; rw [he1, momentExponent]; omega
    rw [h9, h10]
    linear_combination -(κ : ℂ) ^ (e - 1) * h8))
  have h8 := h.leadingMoment_succ hV hN i j k 0
  rw [← he, he1] at h8
  push_cast at h8
  rw [h8] at h7
  linear_combination h7

/-- The coefficients below the order `N` vanish. -/
theorem leadingMoment_eq_zero {i j k : ℕ} (hj : 2 * j + k < N k) (q : ℕ) :
    leadingMoment 𝓕 r N u i j k q = 0 := by
  induction hn : 2 * j + k using Nat.strong_induction_on generalizing i j k q with
  | _ n ih =>
    subst hn
    induction q with
    | succ q hq => rw [h.leadingMoment_succ hV hN, hq, mul_zero]
    | zero =>
      have h1 := h.leadingMoment_recursion hV hN i j k
      have h2 : (j : ℂ) * leadingMoment 𝓕 r N u (i - 1) (j - 1) k 1 = 0 := by
        rcases j with _ | j
        · simp
        · rw [ih (2 * j + k) (by omega) (by omega) 1 (by simp), mul_zero]
      have h3 : (k * (k - 1) : ℂ) * leadingMoment 𝓕 r N u i j (k - 2) 1 = 0 := by
        rcases k with _ | _ | k
        · simp
        · simp
        · have h4 : N (k + 1 + 1) = N k := hN.period k
          rw [show k + 1 + 1 - 2 = k by omega, ih (2 * j + k) (by omega) (by omega) 1 rfl,
            mul_zero]
      have h4 : (2 * j + k - N k : ℂ) / 2 * leadingMoment 𝓕 r N u i j k 0 = 0 := by
        rw [h1]; linear_combination (2 * i : ℂ) * h2 + 1 / 2 * h3
      refine (mul_eq_zero.1 h4).resolve_left (div_ne_zero ?_ two_ne_zero)
      rw [sub_ne_zero]
      exact_mod_cast hj.ne

/-- The coefficient after the leading one vanishes too for the monomials `ξ^m` and `ξ^m t`. -/
theorem tendsto_next_zero (m : ℕ) {k : ℕ} (hk : k < 2) (hkN : k < N k) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ (momentExponent N m k 0 + 1) * moment 𝓕 r u m 0 k 0 κ) atTop
      (𝓝 0) := by
  set e := momentExponent N m k 0 with he
  have he1 : e = 2 + 2 * m + k + N k := by rw [he, momentExponent]; ring
  have he2 : momentExponent N m k 1 = e + 1 := by rw [he1, momentExponent]; ring
  have hz := fun q => h.leadingMoment_eq_zero hV hN (i := m) (j := 0) (k := k) (by omega) q
  obtain ⟨μ₁, h1⟩ := h.exists_tendsto_next hV hN (hz 1)
  rw [he2] at h1
  have h0 := tendsto_of_deriv (Nat.succ_pos e)
    (fun κ _ => hasDerivAt_moment hV.pos h.memLp m 0 k 0 κ) (h.tendsto_moment_zero hV hN m 0 k 0) h1
  have h2 := h.tendsto_leadingMoment hV hN m 0 k 0
  rw [hz 0, ← he] at h2
  have h3 := ((h2.const_mul (Z : ℂ)).add (h1.const_mul (1 / 2 : ℂ))).add
    (h.tendsto_source hV hN m 0 k le_rfl)
  have h4 := tendsto_nhds_unique (h0.const_mul (m + k + 1 : ℂ)) (h3.congr' (by
    filter_upwards [eventually_gt_atTop 0] with κ hκ
    have h5 := h.equation hV m 0 k hκ
    have h6 : (k * (k - 1) : ℂ) = 0 := by interval_cases k <;> simp
    rw [h6] at h5
    push_cast at h5
    rw [Nat.succ_eq_add_one, pow_succ (κ : ℂ) (e + 1), pow_succ (κ : ℂ) e]
    simp only [← he]
    linear_combination -(κ : ℂ) ^ e * h5))
  have h5 : ((e : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
  have h6 : ((k : ℂ) - 1 - N k) * μ₁ = 0 := by
    push_cast at h4
    field_simp at h4
    have h7 : (e : ℂ) = 2 + 2 * m + k + N k := by exact_mod_cast he1
    linear_combination h4 + μ₁ * h7
  have h7 : μ₁ = 0 := by
    refine (mul_eq_zero.1 h6).resolve_left fun h8 => ?_
    have h9 : (k : ℂ) = N k + 1 := by linear_combination h8
    have h10 : k = N k + 1 := by exact_mod_cast h9
    omega
  rw [h7, zero_div] at h0
  exact h0

end IsLevelZero

end MolecularGround
