module

public import MolecularGround.Analysis.WordRelations

/-!
# Raising the order of all words

The order `N` of vanishing of all words takes the values `(0, 1), (2, 1), (2, 3), (4, 3), …` at the
two parities of the power of `t`. For each of them the leading coefficients that have to be shown to
be zero are those of `ξ^m η^r t^ε` with `ε ≤ 1` and `2r + ε = N_ε`
(`WordsVanishBelow.succ_of_reduced`).
-/

open MeasureTheory Filter Topology Set Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r Z b : ℝ} {V : R3 → ℝ} {v w : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {mol : Molecule}
  {u A S : R3 → ℂ} {cb : ℕ → ℝ}

/-! ## The weights -/

/-- The weight that is `n` at the parity of `n` and `n + 1` at the other parity. -/
def weight (n k : ℕ) : ℕ := if (k + n) % 2 = 0 then n else n + 1

lemma isWeight_weight (n : ℕ) : IsWeight (weight n) :=
  ⟨fun k => by unfold weight; split_ifs <;> omega, fun k => by unfold weight; split_ifs <;> omega⟩

lemma weight_of_even {n k : ℕ} (h : (k + n) % 2 = 0) : weight n k = n := ite_eq_left h

lemma weight_of_odd {n k : ℕ} (h : (k + n) % 2 = 1) : weight n k = n + 1 :=
  ite_eq_right (by omega)

/-! ## Relations between the leading coefficients of one function -/

/-- `t² = |y|² - ξη`. -/
lemma moment_add_two (hr : 0 < r) (hu : MemLp u 2 volume) (i j k q : ℕ) (κ : ℝ) :
    moment 𝓕 r u i j (k + 2) q κ =
      moment 𝓕 r u i j k (q + 2) κ - moment 𝓕 r u (i + 1) (j + 1) k q κ := by
  have h := fun i j k q => (hasSimplePole_momentKernel (𝓕 := 𝓕) hr i j k q).integrable_exp hu κ
  rw [moment, moment, moment, laplaceIntegral, laplaceIntegral, laplaceIntegral,
    ← integral_sub (h _ _ _ _) (h _ _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h1 := 𝓕.norm_sq y
  simp only [Complex.real_smul, momentKernel, Frame.mono]
  push_cast at h1 ⊢
  linear_combination -(Complex.exp (-(κ * ‖y‖)) * (‖y‖ ^ q * (‖y‖ : ℂ)⁻¹ * cutoff r (‖y‖ ^ 2)) *
    (𝓕.ξ y ^ i * 𝓕.η y ^ j * 𝓕.t y ^ k) * u y) * h1

namespace IsLevelZero

variable (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) (h : IsLevelZero mol 𝓕 r Z V N b u)
include hV hN h

lemma leadingMoment_add_two {i j k : ℕ} (hk : 2 * j + k < N k) (q : ℕ) :
    leadingMoment 𝓕 r N u i j (k + 2) q = -leadingMoment 𝓕 r N u (i + 1) (j + 1) k q := by
  have h1 := h.tendsto_leadingMoment hV hN i j k (q + 2)
  have h2 := h.tendsto_leadingMoment hV hN (i + 1) (j + 1) k q
  rw [show momentExponent N i k (q + 2) = momentExponent N i (k + 2) q by
    rw [momentExponent, momentExponent, hN.period]; ring] at h1
  rw [show momentExponent N (i + 1) k q = momentExponent N i (k + 2) q by
    rw [momentExponent, momentExponent, hN.period]; ring] at h2
  refine tendsto_nhds_unique (h.tendsto_leadingMoment hV hN i j (k + 2) q) ?_
  have h3 := h1.sub h2
  rw [h.leadingMoment_eq_zero hV hN hk, zero_sub] at h3
  refine h3.congr fun κ => ?_
  rw [moment_add_two hV.pos h.memLp]
  ring

/-- The coefficients with a power of `t` at most one give all coefficients of the lowest order. -/
lemma leadingMoment_eq_zero_of_reduced {ε n : ℕ} (hn : N ε = n)
    (h0 : ∀ m j, 2 * j + ε = n → leadingMoment 𝓕 r N u m j ε 0 = 0) (l i j : ℕ)
    (hj : 2 * j + (ε + 2 * l) = n) : leadingMoment 𝓕 r N u i j (ε + 2 * l) 0 = 0 := by
  have hl : ∀ l, N (ε + 2 * l) = n := fun l => by
    induction l with
    | zero => exact hn
    | succ l ih => rw [← ih, show ε + 2 * (l + 1) = ε + 2 * l + 2 by ring, hN.period]
  induction l generalizing i j with
  | zero => exact h0 i j (by omega)
  | succ l ih =>
    rw [show ε + 2 * (l + 1) = ε + 2 * l + 2 by ring, h.leadingMoment_add_two hV hN
      (by rw [hl]; omega), ih _ _ (by omega), neg_zero]

/-- One more factor `ξη`. -/
lemma leadingMoment_step {j ε n s : ℕ} (hε : ε < 2) (hn : N ε = n)
    (hs : 2 * (j + 1) + ε = n + 2 * s) (i : ℕ) :
    (s : ℂ) * leadingMoment 𝓕 r N u (i + 1) (j + 1) ε 0 =
      2 * (i + 1) * (j + 1) * (2 + 2 * i + ε + n) * leadingMoment 𝓕 r N u i j ε 0 := by
  have h1 := h.leadingMoment_recursion hV hN (i + 1) (j + 1) ε
  have h2 : (ε : ℂ) * (ε - 1) = 0 := by interval_cases ε <;> simp
  have h3 : (2 * ((j + 1 : ℕ) : ℂ) + ε - N ε) / 2 = s := by
    have : (2 * ((j + 1 : ℕ) : ℂ) + ε) = n + 2 * s := by exact_mod_cast hs
    rw [this, hn]; ring
  have h4 := h.leadingMoment_succ hV hN i j ε 0
  rw [momentExponent, hn] at h4
  rw [h3, h2, zero_div, zero_mul, add_zero, Nat.add_sub_cancel, Nat.add_sub_cancel, h4] at h1
  rw [h1]
  push_cast
  ring

end IsLevelZero

/-! ## Raising the order -/

lemma leadingMoment_zero_of_zero (hr : 0 < r) (hu : IsInLevel mol b u) (h0 : u 0 = 0)
    (hN : N 0 = 0) : leadingMoment 𝓕 r N u 0 0 0 0 = 0 := by
  obtain ⟨g, hg, hs, h1, -⟩ := hu.exists_homogeneous_expansion
  have h2 : ∀ y, g 0 y = 0 := fun y => by
    obtain ⟨C, hC⟩ := h1 r 1
    have h3 := hC 0 (by simpa using hr.le)
    have h4 := hs 0 0 y le_rfl
    simp only [Finset.range_one, Finset.sum_singleton, h0, zero_sub, norm_neg, norm_zero, pow_one,
      mul_zero, norm_le_zero_iff] at h3
    rw [zero_smul, pow_zero, one_mul, h3] at h4
    simpa using h4.symm
  obtain ⟨B, hB⟩ := exists_moment_series (𝓕 := 𝓕) hr hu.continuous hg hs 1 (h1 r 1) 0 0 0 0
  refine Tendsto.limUnder_eq (squeeze_zero_norm' (a := fun κ => |B| * κ⁻¹) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul |B|))
  filter_upwards [eventually_ge_atTop 1] with κ hκ
  have hκ0 : 0 < κ := by linarith
  have h3 := hB κ hκ
  have h4 : homogeneousMoment 𝓕 (g 0) 0 0 0 0 = 0 := by
    simp [homogeneousMoment, laplaceIntegral, h2]
  rw [Finset.sum_range_one, h4, zero_mul, sub_zero] at h3
  rw [momentExponent, hN, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
  calc _ ≤ κ ^ 2 * (|B| * κ⁻¹ ^ 3) := by
        gcongr
        exact h3.trans (by gcongr; exact le_abs_self B)
    _ = |B| * κ⁻¹ * (κ * κ⁻¹) ^ 2 := by ring
    _ = _ := by rw [mul_inv_cancel₀ hκ0.ne', one_pow, mul_one]

namespace WordsVanishBelow

variable (hC : Continuum) (hO : OneElectronLevels) (hR : ReducedInverse) (hmol : 0 < mol.numNuclei)
  (hE : HasNucleusExpansion mol 𝓕 r V v S w cb) (hA : ∃ b < 0, IsInLevel mol b A)

/-- The next weight, if the coefficients at the lower parity are zero. -/
lemma succ_of_reduced {n ε : ℕ} (hE : HasNucleusExpansion mol 𝓕 r V v S w cb)
    (hA : ∃ b < 0, IsInLevel mol b A) (h : WordsVanishBelow mol 𝓕 r (weight n) A) (hε : ε < 2)
    (hεn : (ε + n) % 2 = 0) (h0 : ∀ G, IsWord mol 𝓕.ζ A G → ∀ m j, 2 * j + ε = n →
      leadingMoment 𝓕 r (weight n) G m j ε 0 = 0) :
    WordsVanishBelow mol 𝓕 r (weight (n + 1)) A := by
  intro G hG i j k hk
  have hN := isWeight_weight n
  obtain ⟨b, -, h1⟩ := h.isLevelZero hE hA hG
  by_cases hk2 : 2 * j + k < weight n k
  · exact h G hG i j k hk2
  · have h2 : (k + n) % 2 = 0 := by
      by_contra h3
      rw [weight_of_odd (by omega)] at hk2
      rw [weight_of_even (by omega)] at hk
      omega
    rw [weight_of_even h2] at hk2
    rw [weight_of_odd (by omega)] at hk
    have h3 : 2 * j + k = n := by omega
    obtain ⟨l, rfl⟩ : ∃ l, k = ε + 2 * l := ⟨(k - ε) / 2, by omega⟩
    have h4 := h1.leadingMoment_eq_zero_of_reduced hE.expansion hN (weight_of_even hεn)
      (h0 G hG) l i j h3
    have h5 := h1.tendsto_leadingMoment hE.expansion hN i j (ε + 2 * l) 0
    rw [h4] at h5
    refine h5.congr fun κ => ?_
    rw [show 2 * ((i : ℝ) + j + (ε + 2 * l : ℕ) + 1) =
      (momentExponent (weight n) i (ε + 2 * l) 0 : ℕ) by
        rw [momentExponent, weight_of_even h2, ← h3]; push_cast; ring,
      Real.rpow_natCast, Complex.real_smul, Complex.ofReal_pow]

end WordsVanishBelow

end MolecularGround
