module

public import MolecularGround.Analysis.Moments

/-!
# The size of the moments of a solution near a nucleus

The potential `V` of the other nuclei has an expansion in monomials at the origin. A monomial raises
the exponent of a moment by at least as much as the order that belongs to it, so multiplication by
`V` keeps the size of the moments (`isSmall_potential`). In the equation of the moments this wins
one power of `κ` (`isSmall_step`). The induction starts from the inequality of Cauchy and Schwarz
(`isSmall_crude`).
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- `w` has the expansion `∑ v_{abd} ξ^a η^b t^d` at the origin. -/
def HasExpansion (𝓕 : Frame) (r : ℝ) (w : R3 → ℂ) (v : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ K : ℕ, ∃ C, 0 ≤ C ∧ ∀ y, ‖y‖ ≤ r →
    ‖w y - ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
      v a b d * 𝓕.mono a b d y‖ ≤ C * ‖y‖ ^ K

/-- `V` is bounded and has the expansion `∑ v_{abd} ξ^a η^b t^d` at the origin. -/
structure HasMonomialExpansion (𝓕 : Frame) (r : ℝ) (V : R3 → ℝ) (v : ℕ → ℕ → ℕ → ℂ) : Prop where
  pos : 0 < r
  measurable : Measurable V
  bounded : ∃ B, ∀ y, |V y| ≤ B
  expansion : HasExpansion 𝓕 r (fun y => V y) v

variable {𝓕 : Frame} {r : ℝ} {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} {P : Type*} {κc A : P → ℝ}
  {u F : P → R3 → ℂ} {N : ℕ → ℕ} {L : ℤ} {Z : ℝ}

/-- A power that is larger by `1/4` is small in every tier. -/
lemma IsSmall.of_rpow {θ E E₀ : ℝ} {f : P → ℝ → ℂ} (hA : ∀ p, 0 ≤ A p) (hθ : -(1 / 4) ≤ θ)
    (hE : E + 1 / 4 ≤ E₀)
    (h : ∃ C, 0 ≤ C ∧ ∀ p, 1 ≤ κc p → ∀ κ, κc p ≤ κ → ‖f p κ‖ ≤ C * A p * κ ^ (-E₀)) :
    IsSmall κc A θ E f := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨1, C, le_rfl, hC, fun p hp κ hκ => (h p hp κ hκ).trans ?_⟩
  have h0 : 0 < κc p := by linarith
  have h1 : 1 ≤ κ := hp.trans hκ
  have h2 : 1 ≤ κ / κc p := by rwa [one_le_div h0]
  have h3 : κ / κc p ≤ κ := div_le_self (by linarith) hp
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (hA p))
  calc κ ^ (-E₀) ≤ κ ^ (-(1 / 4) + -E) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = κ ^ (-(1 / 4) : ℝ) * κ ^ (-E) := Real.rpow_add (by linarith) _ _
    _ ≤ (κ / κc p) ^ (-(1 / 4) : ℝ) * κ ^ (-E) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
        exact Real.rpow_le_rpow_of_nonpos (by linarith) h3 (by norm_num)
    _ ≤ (κ / κc p) ^ θ * κ ^ (-E) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
        exact Real.rpow_le_rpow_of_exponent_le h2 hθ

lemma neg_quarter_le_momentTier (j k q : ℕ) : -(1 / 4) ≤ momentTier N j k q := by
  unfold momentTier; split_ifs <;> norm_num

lemma momentTier_le_quarter (j k q : ℕ) : momentTier N j k q ≤ 1 / 4 := by
  unfold momentTier; split_ifs <;> norm_num

/-- The norm of a moment kernel. -/
lemma norm_momentKernel_le (i j k q : ℕ) (y : R3) :
    ‖momentKernel 𝓕 r i j k q y‖ ≤ 1 * ‖y‖ ^ ((q : ℝ) - 1 + (i + j + k)) := by
  rw [momentKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (by positivity) (cutoff_nonneg _ _)), one_mul]
  rcases eq_or_ne ‖y‖ 0 with h | h
  · rw [h]; simp only [inv_zero, mul_zero, zero_mul]; positivity
  have h0 : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) h.symm
  calc _ ≤ ‖y‖ ^ q * ‖y‖⁻¹ * 1 * ‖y‖ ^ (i + j + k) := by
        gcongr
        · exact cutoff_le_one _ _
        · exact 𝓕.norm_mono_le i j k y
    _ = _ := by
        rw [Real.rpow_add h0, Real.rpow_sub h0, Real.rpow_natCast, Real.rpow_one, mul_one,
          div_eq_mul_inv, ← Real.rpow_natCast ‖y‖ (i + j + k)]
        push_cast
        ring

/-- **The start.** The moments of a function in `L²`. -/
lemma isSmall_crude (hu : ∀ p, MemLp (u p) 2 volume) (hA0 : ∀ p, 0 ≤ A p)
    (hA : ∀ p, 1 ≤ κc p → l2Norm (u p) ≤ κc p * A p) (i j k q : ℕ) :
    IsSmall κc A (momentTier N j k q) (momentSize N (-2) i j k q)
      fun p => moment 𝓕 r (u p) i j k q := by
  have hs : -(3 / 2) < (q : ℝ) - 1 + (i + j + k) := by
    have : (0 : ℝ) ≤ q + (i + j + k) := by positivity
    linarith
  obtain ⟨C, hC, h⟩ := exists_norm_laplaceIntegral_le hs
  refine IsSmall.of_rpow (E₀ := (q : ℝ) + (i + j + k) - 1 / 2) hA0
    (neg_quarter_le_momentTier j k q) ?_ ⟨C, hC, fun p hp κ hκ => ?_⟩
  · have h1 : momentSize N (-2) i j k q ≤ q + (i + j + k) + 1 / 2 + ((-2 : ℤ) : ℝ) :=
      min_le_right _ _
    push_cast at h1
    linarith
  · have hκ0 : 0 < κ := by linarith
    refine (h _ (u p) 1 zero_le_one (norm_momentKernel_le i j k q) (hu p) κ hκ0).trans ?_
    have h2 : κ ^ (-((q : ℝ) + (i + j + k) - 1 / 2)) =
        κ * κ ^ (-((q : ℝ) - 1 + (i + j + k) + 3 / 2)) := by
      rw [show -((q : ℝ) + (i + j + k) - 1 / 2) =
        1 + -((q : ℝ) - 1 + (i + j + k) + 3 / 2) by ring, Real.rpow_add hκ0, Real.rpow_one]
    rw [h2, one_mul]
    calc _ ≤ C * (κc p * A p) * κ ^ (-((q : ℝ) - 1 + (i + j + k) + 3 / 2)) := by
          gcongr; exact hA p hp
      _ ≤ C * (κ * A p) * κ ^ (-((q : ℝ) - 1 + (i + j + k) + 3 / 2)) := by
          gcongr; exact hA0 p
      _ = _ := by ring

/-- A kernel that is zero near the origin gives arbitrarily small integrals. -/
lemma exists_laplace_le_of_zero_near {b : R3 → ℂ} (hr : 0 < r) (hb : Continuous b)
    (h0 : ∀ y, r < ‖y‖ → b y = 0) (h1 : ∀ y, ‖y‖ < r / 2 → b y = 0) (K : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : R3 → ℂ, MemLp u 2 volume → ∀ κ, 0 < κ →
      ‖laplaceIntegral (fun y => b y * u y) κ‖ ≤ C * l2Norm u * κ ^ (-((K : ℝ) + 3 / 2)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn hb.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hr.le))
  obtain ⟨C, hC, h⟩ := exists_norm_laplaceIntegral_le (s := K) (by
    have : (0 : ℝ) ≤ K := by positivity
    linarith)
  refine ⟨C * (M * (r / 2)⁻¹ ^ K), by positivity, fun u hu κ hκ =>
    (h b u (M * (r / 2)⁻¹ ^ K) (by positivity) (fun y => ?_) hu κ hκ).trans (le_of_eq (by ring))⟩
  rw [Real.rpow_natCast]
  rcases lt_or_ge ‖y‖ (r / 2) with h2 | h2
  · rw [h1 y h2, norm_zero]; positivity
  rcases lt_or_ge r ‖y‖ with h3 | h3
  · rw [h0 y h3, norm_zero]; positivity
  calc ‖b y‖ ≤ M * 1 := by rw [mul_one]; exact hM y (by simpa using h3)
    _ ≤ M * ((r / 2)⁻¹ * ‖y‖) ^ K := by
        gcongr
        refine one_le_pow₀ ?_
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact h2
    _ = _ := by rw [mul_pow]; ring

/-- The terms with derivatives of the cutoff are smaller than every power. -/
lemma isSmall_cutoffError (hr : 0 < r) (hu : ∀ p, MemLp (u p) 2 volume) (hA0 : ∀ p, 0 ≤ A p)
    (hA : ∀ p, 1 ≤ κc p → l2Norm (u p) ≤ κc p * A p) (i j k q : ℕ) {θ : ℝ} (hθ : -(1 / 4) ≤ θ)
    (E : ℝ) : IsSmall κc A θ E fun p => cutoffError 𝓕 r (u p) i j k q := by
  obtain ⟨K, hK⟩ := exists_nat_ge (E + 1)
  have h0 : ∀ y : R3, ‖y‖ < r / 2 → cutoff₁ r (‖y‖ ^ 2) = 0 ∧ cutoff₂ r (‖y‖ ^ 2) = 0 := by
    intro y hy
    have h1 : ‖y‖ ^ 2 < r ^ 2 / 2 := by nlinarith [norm_nonneg y]
    exact ⟨cutoff₁_eq_zero hr (.inl h1), cutoff₂_eq_zero hr (.inl h1)⟩
  have hc1 := (contDiff_cutoff₁ r).continuous
  have hc2 := (contDiff_cutoff₂ r).continuous
  have hcm := (𝓕.contDiff_mono i j k).continuous
  obtain ⟨C₁, hC₁, h1⟩ := exists_laplace_le_of_zero_near (b := cutoffKernel 𝓕 r i j k q) hr
    (by unfold cutoffKernel; fun_prop) (hasSimplePole_cutoffKernel hr i j k q).zero
    (fun y hy => by rw [cutoffKernel, (h0 y hy).1, (h0 y hy).2]; simp) K
  have h2 : ∀ q, ∃ C, 0 ≤ C ∧ ∀ u : R3 → ℂ, MemLp u 2 volume → ∀ κ, 0 < κ →
      ‖laplaceIntegral (fun y => cutoffKernel' 𝓕 r i j k q y * u y) κ‖ ≤
        C * l2Norm u * κ ^ (-((K : ℝ) + 3 / 2)) := fun q =>
    exists_laplace_le_of_zero_near hr (by unfold cutoffKernel'; fun_prop)
      (hasSimplePole_cutoffKernel' hr i j k q).zero
      (fun y hy => by rw [cutoffKernel', (h0 y hy).1]; simp) K
  obtain ⟨C₂, hC₂, h2'⟩ := h2 q
  obtain ⟨C₃, hC₃, h3⟩ := h2 (q - 1)
  refine IsSmall.of_rpow (E₀ := (K : ℝ) - 1 / 2) hA0 hθ (by linarith)
    ⟨C₁ + 2 * C₂ + 2 * q * C₃, by positivity, fun p hp κ hκ => ?_⟩
  have hκ1 : 1 ≤ κ := hp.trans hκ
  have hκ0 : 0 < κ := by linarith
  set a := κ ^ (-((K : ℝ) + 3 / 2)) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hκ0.le _
  have h4 : κ ^ (-((K : ℝ) - 1 / 2)) = κ ^ 2 * a := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_add hκ0]; push_cast; ring_nf
  have hl := l2Norm_nonneg (u p)
  have h5 : l2Norm (u p) ≤ κ * A p :=
    (hA p hp).trans (mul_le_mul_of_nonneg_right hκ (hA0 p))
  have h6 := h1 (u p) (hu p) κ hκ0
  have h7 := h2' (u p) (hu p) κ hκ0
  have h8 := h3 (u p) (hu p) κ hκ0
  have h9 : ‖(2 * κ : ℂ)‖ = 2 * κ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le]; simp
  have h10 : ‖(2 * q : ℂ)‖ = 2 * q := by simp
  rw [cutoffError]
  calc _ ≤ C₁ * l2Norm (u p) * a + 2 * κ * (C₂ * l2Norm (u p) * a) +
        2 * q * (C₃ * l2Norm (u p) * a) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h6 ?_)) ?_)
        · rw [norm_mul, h9]; gcongr
        · rw [norm_mul, h10]; gcongr
    _ ≤ κ * (C₁ * l2Norm (u p) * a) + 2 * κ * (C₂ * l2Norm (u p) * a) +
        κ * (2 * q * (C₃ * l2Norm (u p) * a)) := by
        exact add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) hκ1) le_rfl)
          (le_mul_of_one_le_left (by positivity) hκ1)
    _ = (C₁ + 2 * C₂ + 2 * q * C₃) * κ * a * l2Norm (u p) := by ring
    _ ≤ (C₁ + 2 * C₂ + 2 * q * C₃) * κ * a * (κ * A p) := by gcongr
    _ = _ := by rw [h4]; ring

/-- A weight function that changes by at most one between the parities. -/
structure IsWeight (N : ℕ → ℕ) : Prop where
  period : ∀ k, N (k + 2) = N k
  step : ∀ k, N k ≤ N (k + 1) + 1

lemma IsWeight.le_add (hN : IsWeight N) (k d : ℕ) : N k ≤ N (k + d) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := hN.step (k + d)
    rw [add_assoc k d 1] at h1
    omega

/-- Multiplication by a monomial does not lower the exponent. -/
lemma momentSize_le_add (hN : IsWeight N) (i j k q a b d : ℕ) :
    momentSize N L i j k q ≤ momentSize N L (i + a) (j + b) (k + d) q := by
  have h : (N k : ℝ) ≤ N (k + d) + d := by exact_mod_cast hN.le_add k d
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) ≤ b := by positivity
  have hd : (0 : ℝ) ≤ d := by positivity
  unfold momentSize
  push_cast
  exact min_le_min (by linarith) (by linarith)

/-- **The moments of a product** with a function that has an expansion. -/
theorem exists_moment_expansion {w : R3 → ℂ} (hr : 0 < r) (hw : Measurable w)
    (hwb : ∃ B, ∀ y, ‖w y‖ ≤ B) (h : HasExpansion 𝓕 r w v) (K i j k q : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : R3 → ℂ, MemLp u 2 volume → ∀ κ > 0,
      ‖moment 𝓕 r (fun y => w y * u y) i j k q κ - ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
        ∑ d ∈ Finset.range K, v a b d * moment 𝓕 r u (i + a) (j + b) (k + d) q κ‖ ≤
          C * l2Norm u * κ ^ (-((q : ℝ) + (i + j + k) + K + 1 / 2)) := by
  obtain ⟨C, hC, hwK⟩ := h K
  have hs : -(3 / 2) < (q : ℝ) - 1 + (i + j + k) + K := by
    have : (0 : ℝ) ≤ q + (i + j + k) + K := by positivity
    linarith
  obtain ⟨C', hC', h1⟩ := exists_norm_laplaceIntegral_le hs
  refine ⟨C' * C, by positivity, fun u hu κ hκ => ?_⟩
  set T : R3 → ℂ := fun y => ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
    v a b d * 𝓕.mono a b d y with hT
  have hP := fun i j k q => hasSimplePole_momentKernel (𝓕 := 𝓕) hr i j k q
  have h2 : ∀ a b, _ := fun a b => HasSimplePole.laplace_sum (Finset.range K)
    (b := fun d y => v a b d * momentKernel 𝓕 r (i + a) (j + b) (k + d) q y)
    (fun d _ => (hP _ _ _ q).const_mul _) hu κ
  have h3 : ∀ a, _ := fun a => HasSimplePole.laplace_sum (Finset.range K)
    (fun b _ => (h2 a b).1) hu κ
  have h4 := HasSimplePole.laplace_sum (Finset.range K) (fun a _ => (h3 a).1) hu κ
  have hkey : ∀ y, ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
      v a b d * momentKernel 𝓕 r (i + a) (j + b) (k + d) q y =
        momentKernel 𝓕 r i j k q y * T y := by
    intro y
    simp only [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun d _ => ?_
    simp only [momentKernel, Frame.mono, pow_add]
    ring
  have h5 : ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
      v a b d * moment 𝓕 r u (i + a) (j + b) (k + d) q κ =
      laplaceIntegral (fun y => momentKernel 𝓕 r i j k q y * T y * u y) κ := by
    simp only [← hkey]
    rw [h4.2]
    simp only [(h3 _).2, (h2 _ _).2, HasSimplePole.laplace_const_mul, moment]
  have h6 : HasSimplePole r fun y => momentKernel 𝓕 r i j k q y * T y := by
    simp only [← hkey]; exact h4.1
  have h7 : HasSimplePole r fun y => momentKernel 𝓕 r i j k q y * (w y - T y) := by
    obtain ⟨B, hB⟩ := hwb
    refine (congrArg (HasSimplePole r) (funext fun y => ?_)).mpr
      (((hP i j k q).mul_bounded hw hB).add (h6.const_mul (-1)))
    ring
  have h8 : moment 𝓕 r (fun y => w y * u y) i j k q κ =
      laplaceIntegral (fun y => momentKernel 𝓕 r i j k q y * T y * u y) κ +
        laplaceIntegral (fun y => momentKernel 𝓕 r i j k q y * (w y - T y) * u y) κ := by
    rw [← HasSimplePole.laplace_add h6 h7 hu]
    unfold moment
    congr 1
    funext y
    ring
  rw [h5, h8, add_sub_cancel_left]
  refine (h1 _ u C hC (fun y => ?_) hu κ hκ).trans (le_of_eq ?_)
  · rcases lt_or_ge r ‖y‖ with h2 | h2
    · rw [(hP i j k q).zero y h2, zero_mul, norm_zero]; positivity
    rw [norm_mul]
    rcases eq_or_ne ‖y‖ 0 with h3 | h3
    · have h4 : momentKernel 𝓕 r i j k q y = 0 := by simp [momentKernel, h3]
      rw [h4, norm_zero, zero_mul]; positivity
    have h0 : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) h3.symm
    calc _ ≤ (1 * ‖y‖ ^ ((q : ℝ) - 1 + (i + j + k))) * (C * ‖y‖ ^ K) :=
          mul_le_mul (norm_momentKernel_le i j k q y) (hwK y h2) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Real.rpow_add h0 _ (K : ℝ), Real.rpow_natCast]; ring
  · ring_nf

/-- **Multiplication by the potential** keeps the size of the moments. -/
theorem isSmall_potential (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hu : ∀ p, MemLp (u p) 2 volume) (hA0 : ∀ p, 0 ≤ A p)
    (hA : ∀ p, 1 ≤ κc p → l2Norm (u p) ≤ κc p * A p)
    (h : ∀ i j k q, IsSmall κc A (momentTier N j k q) (momentSize N L i j k q)
      fun p => moment 𝓕 r (u p) i j k q) (i j k q : ℕ) :
    IsSmall κc A (1 / 4) (momentSize N L i j k q)
      fun p => moment 𝓕 r (fun y => V y * u p y) i j k q := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((L : ℝ) + 2)
  obtain ⟨B, hB⟩ := hV.bounded
  obtain ⟨C, hC, h1⟩ := exists_moment_expansion hV.pos
    (Complex.measurable_ofReal.comp hV.measurable)
    ⟨B, fun y => by simpa using hB y⟩ hV.expansion K i j k q
  have hsum : IsSmall κc A (1 / 4) (momentSize N L i j k q) fun p κ =>
      ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
        v a b d * moment 𝓕 r (u p) (i + a) (j + b) (k + d) q κ := by
    refine IsSmall.sum _ fun a _ => IsSmall.sum _ fun b _ => IsSmall.sum _ fun d _ => ?_
    refine ((h (i + a) (j + b) (k + d) q).mono hA0 (momentSize_le_add hN i j k q a b d)
      ?_).const_mul _
    linarith [momentTier_le_quarter (N := N) (j + b) (k + d) q,
      momentSize_le_add (L := L) hN i j k q a b d]
  have hrem : IsSmall κc A (1 / 4) (momentSize N L i j k q) fun p κ =>
      moment 𝓕 r (fun y => V y * u p y) i j k q κ -
        ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
          v a b d * moment 𝓕 r (u p) (i + a) (j + b) (k + d) q κ := by
    refine IsSmall.of_rpow (E₀ := (q : ℝ) + (i + j + k) + K - 1 / 2) hA0 (by norm_num) ?_
      ⟨C, hC, fun p hp κ hκ => ?_⟩
    · have h1 : momentSize N L i j k q ≤ q + (i + j + k) + 1 / 2 + L := min_le_right _ _
      linarith
    · have hκ0 : 0 < κ := by linarith
      refine (h1 (u p) (hu p) κ hκ0).trans ?_
      have h2 : κ ^ (-((q : ℝ) + (i + j + k) + K - 1 / 2)) =
          κ * κ ^ (-((q : ℝ) + (i + j + k) + K + 1 / 2)) := by
        rw [show -((q : ℝ) + (i + j + k) + K - 1 / 2) =
          1 + -((q : ℝ) + (i + j + k) + K + 1 / 2) by ring, Real.rpow_add hκ0, Real.rpow_one]
      have h3 : l2Norm (u p) ≤ κ * A p :=
        (hA p hp).trans (mul_le_mul_of_nonneg_right hκ (hA0 p))
      rw [h2]
      calc _ ≤ C * (κ * A p) * κ ^ (-((q : ℝ) + (i + j + k) + K + 1 / 2)) := by gcongr
        _ = _ := by ring
  refine (hsum.add hrem).congr (κ₀ := 0) fun p _ κ _ => ?_
  ring

lemma momentSize_add_one (i j k q : ℕ) :
    momentSize N (L + 1) i j k q - 1 + 1 ≤ momentSize N L i j k (q + 1) := by
  unfold momentSize
  push_cast
  rw [sub_add_cancel]
  exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))

/-- What has the size of a moment with one more power of `|y|` is small enough as a source. -/
lemma IsSmall.source_of {f : P → ℝ → ℂ} {i j k q : ℕ} (hA0 : ∀ p, 0 ≤ A p)
    (h : IsSmall κc A (1 / 4) (momentSize N L i j k (q + 1)) f) :
    IsSmall κc A (momentTier N j k q) (momentSize N (L + 1) i j k q - 1) f := by
  have h1 := momentSize_add_one (N := N) (L := L) i j k q
  exact h.mono hA0 (by linarith) (by linarith [neg_quarter_le_momentTier (N := N) j k q])

/-- **One step.** The potential and the source win a power of `κ`. -/
theorem isSmall_step (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hsol : ∀ p, SolvesNear Z V r (u p) (F p)) (hκ : ∀ p, 0 < κc p)
    (hu : ∀ p, MemLp (u p) 2 volume)
    (hF : ∀ p, IntegrableOn (F p) (Metric.closedBall 0 r) volume) (hA0 : ∀ p, 0 ≤ A p)
    (hA : ∀ p, 1 ≤ κc p → l2Norm (u p) ≤ κc p * A p)
    (h : ∀ i j k q, IsSmall κc A (momentTier N j k q) (momentSize N L i j k q)
      fun p => moment 𝓕 r (u p) i j k q)
    (hS : ∀ i j k q, IsSmall κc A (momentTier N j k q) (momentSize N (L + 1) i j k q - 1)
      fun p κ => moment 𝓕 r (F p) i j k (q + 1) κ +
        κc p ^ 2 / 2 * moment 𝓕 r (u p) i j k (q + 1) κ)
    (hT : ∀ i j k : ℕ, 2 * j + k < N k → (i + j + k + 2 : ℤ) ≤ L + 1 → ∃ κ₁, ∀ p, κ₁ ≤ κc p →
      Tendsto (fun κ : ℝ => κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r (u p) i j k 0 κ) atTop
        (𝓝 0)) (i j k q : ℕ) :
    IsSmall κc A (momentTier N j k q) (momentSize N (L + 1) i j k q)
      fun p => moment 𝓕 r (u p) i j k q := by
  obtain ⟨B, hB⟩ := hV.bounded
  refine (isMomentSystem_moment hsol hV.pos hV.measurable hB hu hF hκ).isSmall hA0 hN.period
    (fun i j k q => ?_) hT i j k q
  have h1 := (isSmall_potential hV hN hu hA0 hA h i j k (q + 1)).source_of hA0
  have h2 := isSmall_cutoffError (𝓕 := 𝓕) hV.pos hu hA0 hA i j k q
    (neg_quarter_le_momentTier (N := N) j k q) (momentSize N (L + 1) i j k q - 1)
  refine (((hS i j k q).add h1).add h2).congr (κ₀ := 0) fun p _ κ _ => ?_
  rw [momentSource]
  ring

/-- The exponent that belongs to a function with a zero of the order `N`. -/
def naturalSize (N : ℕ → ℕ) (i k q : ℕ) : ℝ := 2 + 2 * i + k + q + N k

lemma momentSize_eq_naturalSize {i j k q : ℕ} (hL : (2 + i + N k : ℤ) ≤ L) :
    momentSize N L i j k q = naturalSize N i k q := by
  refine min_eq_left ?_
  have h : (2 + i + N k : ℝ) ≤ L := by exact_mod_cast hL
  have hj : (0 : ℝ) ≤ j := by positivity
  linarith

lemma momentSize_le_naturalSize (i j k q : ℕ) : momentSize N L i j k q ≤ naturalSize N i k q :=
  min_le_left _ _

/-- **The size of the moments of a solution**, if the source has the size that belongs to it. -/
theorem isSmall_natural (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hsol : ∀ p, SolvesNear Z V r (u p) (F p)) (hκ : ∀ p, 0 < κc p)
    (hu : ∀ p, MemLp (u p) 2 volume)
    (hF : ∀ p, IntegrableOn (F p) (Metric.closedBall 0 r) volume) (hA0 : ∀ p, 0 ≤ A p)
    (hA : ∀ p, 1 ≤ κc p → l2Norm (u p) ≤ κc p * A p)
    (hS : ∀ i j k q, IsSmall κc A (momentTier N j k q) (naturalSize N i k q - 1)
      fun p κ => moment 𝓕 r (F p) i j k (q + 1) κ +
        κc p ^ 2 / 2 * moment 𝓕 r (u p) i j k (q + 1) κ)
    (hT : ∀ i j k : ℕ, 2 * j + k < N k → ∃ κ₁, ∀ p, κ₁ ≤ κc p →
      Tendsto (fun κ : ℝ => κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r (u p) i j k 0 κ) atTop
        (𝓝 0)) (i j k q : ℕ) :
    IsSmall κc A (momentTier N j k q) (naturalSize N i k q)
      fun p => moment 𝓕 r (u p) i j k q := by
  have h : ∀ n : ℕ, ∀ i j k q, IsSmall κc A (momentTier N j k q)
      (momentSize N ((n : ℤ) - 2) i j k q) fun p => moment 𝓕 r (u p) i j k q := by
    intro n
    induction n with
    | zero => simpa using isSmall_crude hu hA0 hA
    | succ n ih =>
      have h1 : (((n + 1 : ℕ) : ℤ) - 2) = ((n : ℤ) - 2) + 1 := by push_cast; ring
      rw [h1]
      refine isSmall_step hV hN hsol hκ hu hF hA0 hA ih (fun i j k q => ?_)
        fun i j k h2 _ => hT i j k h2
      have h3 := momentSize_le_naturalSize (N := N) (L := (n : ℤ) - 2 + 1) i j k q
      exact (hS i j k q).mono hA0 (by linarith) (by linarith)
  have h1 := h (i + N k + 4) i j k q
  rwa [momentSize_eq_naturalSize (by push_cast; linarith)] at h1

end MolecularGround
