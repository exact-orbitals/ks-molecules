module

public import MolecularGround.Analysis.MomentSize
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# The potential of the other nuclei near the origin

For a nucleus at `R ≠ 0` one has `|y - R|² = |R|² (1 - z)`, where `z` is a polynomial in the
coordinates `ξ`, `η`, `t` without a constant term. So the binomial series gives expansions of
`1/|y - R|` and of its derivative along `ζ` in monomials `ξ^a η^b t^d`. The coefficients of `η^b`
and `η^b t` in the derivative are computed.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r : ℝ} {w w' : R3 → ℂ} {v v' : ℕ → ℕ → ℕ → ℂ}

lemma HasExpansion.congr (h : HasExpansion 𝓕 r w v) (hw : ∀ y, ‖y‖ ≤ r → w y = w' y) :
    HasExpansion 𝓕 r w' v := fun K => by
  obtain ⟨C, hC, h⟩ := h K
  exact ⟨C, hC, fun y hy => hw y hy ▸ h y hy⟩

lemma HasExpansion.sum {ι : Type*} (s : Finset ι) {w : ι → R3 → ℂ} {v : ι → ℕ → ℕ → ℕ → ℂ}
    (h : ∀ i ∈ s, HasExpansion 𝓕 r (w i) (v i)) (c : ι → ℂ) :
    HasExpansion 𝓕 r (fun y => ∑ i ∈ s, c i * w i y) fun a b d => ∑ i ∈ s, c i * v i a b d := by
  intro K
  choose! C hC h using fun i hi => h i hi K
  refine ⟨∑ i ∈ s, ‖c i‖ * C i, Finset.sum_nonneg fun i hi => mul_nonneg (norm_nonneg _) (hC i hi),
    fun y hy => ?_⟩
  have h1 : ∑ i ∈ s, c i * w i y - ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
      ∑ d ∈ Finset.range K, (∑ i ∈ s, c i * v i a b d) * 𝓕.mono a b d y =
      ∑ i ∈ s, c i * (w i y - ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
        v i a b d * 𝓕.mono a b d y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm' (t' := Finset.range K) (s' := fun _ => s) (by simp [and_comm])]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm' (t' := Finset.range K) (s' := fun _ => s) (by simp [and_comm])]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm' (t' := Finset.range K) (s' := fun _ => s) (by simp [and_comm])]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h1, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi y hy) (norm_nonneg _)

/-! ### Polynomials in `ξ`, `η`, `t` -/

/-- The value of a polynomial in `ξ`, `η`, `t`. -/
def frameEval (𝓕 : Frame) (y : R3) : MvPolynomial (Fin 3) ℂ →+* ℂ :=
  MvPolynomial.eval ![𝓕.ξ y, 𝓕.η y, 𝓕.t y]

/-- The exponent of the monomial `ξ^a η^b t^d`. -/
def expo (a b d : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d

lemma expo_apply (a b d : ℕ) : expo a b d 0 = a ∧ expo a b d 1 = b ∧ expo a b d 2 = d := by
  simp [expo]

lemma expo_eq (m : Fin 3 →₀ ℕ) : expo (m 0) (m 1) (m 2) = m := by
  ext i
  fin_cases i
  · exact (expo_apply _ _ _).1
  · exact (expo_apply _ _ _).2.1
  · exact (expo_apply _ _ _).2.2

lemma expo_inj {a b d : ℕ} {m : Fin 3 →₀ ℕ} : m = expo a b d ↔ m 0 = a ∧ m 1 = b ∧ m 2 = d := by
  constructor
  · rintro rfl; exact expo_apply _ _ _
  · rintro ⟨rfl, rfl, rfl⟩; exact (expo_eq m).symm

lemma frameEval_monomial (m : Fin 3 →₀ ℕ) (c : ℂ) (y : R3) :
    frameEval 𝓕 y (MvPolynomial.monomial m c) = c * 𝓕.mono (m 0) (m 1) (m 2) y := by
  rw [frameEval, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_three]
  rfl

lemma norm_mono_le_pow {y : R3} (hy : ‖y‖ ≤ r) {a b d K : ℕ} (h : K ≤ a + b + d) :
    ‖𝓕.mono a b d y‖ ≤ r ^ (a + b + d - K) * ‖y‖ ^ K := by
  refine (𝓕.norm_mono_le a b d y).trans ?_
  rw [← Nat.sub_add_cancel h, pow_add, Nat.add_sub_cancel]
  gcongr

/-- A polynomial is its own expansion. -/
lemma hasExpansion_frameEval (hr : 0 ≤ r) (P : MvPolynomial (Fin 3) ℂ) :
    HasExpansion 𝓕 r (fun y => frameEval 𝓕 y P) fun a b d => P.coeff (expo a b d) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    intro K
    refine ⟨‖c‖ * r ^ (m 0 + m 1 + m 2 - K), by positivity, fun y hy => ?_⟩
    simp only [frameEval_monomial, MvPolynomial.coeff_monomial, expo_inj, ite_mul, zero_mul]
    by_cases h : m 0 < K ∧ m 1 < K ∧ m 2 < K
    · have h1 : ∀ a b d, (if m 0 = a ∧ m 1 = b ∧ m 2 = d then c * 𝓕.mono a b d y else 0) =
          if m 0 = a then if m 1 = b then if m 2 = d then c * 𝓕.mono a b d y else 0 else 0
            else 0 := fun a b d => by split_ifs <;> simp_all
      simp only [h1, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
        Finset.mem_range, h, ite_true, sub_self, norm_zero]
      positivity
    · rw [Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero
        fun d hd => ite_eq_right fun h1 => h (by simp only [Finset.mem_range] at ha hb hd; omega),
        sub_zero, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mono_le_pow hy (by omega)) (norm_nonneg _)
  | add P P' h h' =>
    intro K
    obtain ⟨C, hC, h⟩ := h K
    obtain ⟨C', hC', h'⟩ := h' K
    refine ⟨C + C', by positivity, fun y hy => ?_⟩
    simp only [map_add, MvPolynomial.coeff_add, add_mul, Finset.sum_add_distrib]
    rw [add_sub_add_comm]
    exact norm_add_le_of_le (h y hy) (h' y hy)

lemma coeff_pow_eq_zero {p : MvPolynomial (Fin 3) ℂ} (hp : MvPolynomial.constantCoeff p = 0)
    (q : MvPolynomial (Fin 3) ℂ) {a b d n : ℕ} (h : a + b + d < n) :
    (q * p ^ n).coeff (expo a b d) = 0 := by
  rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_mul, MvPolynomial.coe_pow]
  refine MvPowerSeries.coeff_of_lt_order ?_
  have h1 : (n : ℕ∞) ≤ ((p : MvPowerSeries (Fin 3) ℂ) ^ n).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero n (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
      exact hp)
  have h2 : Finsupp.degree (expo a b d) = a + b + d := by simp [expo]
  rw [h2]
  calc ((a + b + d : ℕ) : ℕ∞) < n := by exact_mod_cast h
    _ ≤ _ := h1.trans ((le_add_self).trans MvPowerSeries.le_order_mul)

/-- **The expansion of a power series** in a polynomial without a constant term. -/
theorem hasExpansion_series (hr : 0 ≤ r) {p q : MvPolynomial (Fin 3) ℂ}
    (hp : MvPolynomial.constantCoeff p = 0) {c : ℕ → ℂ} {f : R3 → ℂ}
    (hf : ∀ K : ℕ, ∃ C, 0 ≤ C ∧ ∀ y, ‖y‖ ≤ r →
      ‖f y - ∑ n ∈ Finset.range K, c n * frameEval 𝓕 y p ^ n‖ ≤ C * ‖y‖ ^ K) :
    HasExpansion 𝓕 r (fun y => frameEval 𝓕 y q * f y) fun a b d =>
      ∑ n ∈ Finset.range (a + b + d + 1), c n * (q * p ^ n).coeff (expo a b d) := by
  intro K
  obtain ⟨C₁, hC₁, h1⟩ := hf K
  set P := ∑ n ∈ Finset.range K, MvPolynomial.C (c n) * (q * p ^ n) with hP
  obtain ⟨C₂, hC₂, h2⟩ := hasExpansion_frameEval (𝓕 := 𝓕) hr P K
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖y‖ ≤ r → ‖frameEval 𝓕 y q‖ ≤ M := by
    obtain ⟨C, hC, h⟩ := hasExpansion_frameEval (𝓕 := 𝓕) hr q 0
    exact ⟨C, fun y hy => by simpa using h y hy⟩
  set u : ℕ → ℕ → ℕ → ℂ := fun a b d => P.coeff (expo a b d) -
    ∑ n ∈ Finset.range (a + b + d + 1), c n * (q * p ^ n).coeff (expo a b d) with hu
  have hPc : ∀ a b d, P.coeff (expo a b d) =
      ∑ n ∈ Finset.range K, c n * (q * p ^ n).coeff (expo a b d) := fun a b d => by
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul]
  have h3 : ∀ a b d, a + b + d < K → u a b d = 0 := fun a b d h => by
    rw [hu]
    beta_reduce
    rw [hPc, sub_eq_zero]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_).symm
    rw [coeff_pow_eq_zero hp q (by simpa using hn), mul_zero]
  refine ⟨M * C₁ + C₂ + ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
    ‖u a b d‖ * r ^ (a + b + d - K), ?_, fun y hy => ?_⟩
  · have : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hr))
    positivity
  have h4 : frameEval 𝓕 y P = frameEval 𝓕 y q *
      ∑ n ∈ Finset.range K, c n * frameEval 𝓕 y p ^ n := by
    rw [hP, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h5 : frameEval 𝓕 y (MvPolynomial.C (c n)) = c n := MvPolynomial.eval_C _
    rw [map_mul, map_mul, map_pow, h5]
    ring
  have h5 : ‖frameEval 𝓕 y q * f y - frameEval 𝓕 y P‖ ≤ M * C₁ * ‖y‖ ^ K := by
    rw [h4, ← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul (hM y hy) (h1 y hy) (norm_nonneg _) ((norm_nonneg _).trans (hM y hy))
  have h6 : ‖∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
      u a b d * 𝓕.mono a b d y‖ ≤ (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
        ∑ d ∈ Finset.range K, ‖u a b d‖ * r ^ (a + b + d - K)) * ‖y‖ ^ K := by
    simp only [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ =>
      norm_sum_le_of_le _ fun d _ => ?_
    rcases lt_or_ge (a + b + d) K with h | h
    · rw [h3 a b d h]; simp
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mono_le_pow hy h) (norm_nonneg _)
  refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add₃_le).trans ((add_le_add (add_le_add h5
    (h2 y hy)) h6).trans (le_of_eq (by ring))))
  simp only [hu, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The binomial series, with its remainder. -/
lemma exists_binomial (s : ℝ) : ∃ c : ℕ → ℝ, c 0 = 1 ∧ (∀ n : ℕ, (n + 1) * c (n + 1) =
    (s + n) * c n) ∧ ∀ K : ℕ, ∃ C, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 3 / 4 →
      |1 / (1 - x) ^ s - ∑ n ∈ Finset.range K, c n * x ^ n| ≤ C * |x| ^ K := by
  refine ⟨fun n => Ring.multichoose s n, Ring.multichoose_zero_right s, fun n => ?_, fun K => ?_⟩
  · have h := fun n => Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
    have h1 := h (n + 1)
    rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval,
      ← Polynomial.ascPochhammer_smeval_eq_eval, ← h n, nsmul_eq_mul, nsmul_eq_mul,
      Nat.factorial_succ] at h1
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast at h1
    refine mul_left_cancel₀ h2 ?_
    linear_combination h1
  · obtain ⟨a, ha, C, hC, h⟩ := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero
      s).uniform_geometric_approx' (r' := 7 / 8) (by
        rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]; rw [div_lt_one (by norm_num)]; norm_num)
    refine ⟨C * (a / (7 / 8)) ^ K, by have := ha.1; positivity, fun x hx => ?_⟩
    have h1 := h x (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      refine hx.trans_lt ?_
      push_cast; norm_num) K
    rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    convert h1 using 1
    · rw [FormalMultilinearSeries.partialSum]
      congr 2
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [Ring.multichoose_eq, mul_comm]
    · push_cast
      rw [mul_assoc, ← mul_pow]
      ring

/-! ### One nucleus -/

open MvPolynomial in
/-- The polynomial `z` with `|y - R|² = |R|² (1 - z)`. -/
def nucleusPolynomial (𝓕 : Frame) (R : R3) : MvPolynomial (Fin 3) ℂ :=
  C ((‖R‖ ^ 2 : ℝ) : ℂ)⁻¹ *
    (X 0 * (C (𝓕.η R) - X 1) + C (𝓕.ξ R) * X 1 + X 2 * (C (2 * 𝓕.t R) - X 2))

lemma frameEval_C (y : R3) (c : ℂ) : frameEval 𝓕 y (MvPolynomial.C c) = c := MvPolynomial.eval_C _

lemma frameEval_X (y : R3) : frameEval 𝓕 y (MvPolynomial.X 0) = 𝓕.ξ y ∧
    frameEval 𝓕 y (MvPolynomial.X 1) = 𝓕.η y ∧ frameEval 𝓕 y (MvPolynomial.X 2) = 𝓕.t y := by
  simp [frameEval]

lemma norm_sub_sq_eq {R : R3} (hR : R ≠ 0) (y : R3) : ((‖y - R‖ ^ 2 : ℝ) : ℂ) =
    ((‖R‖ ^ 2 : ℝ) : ℂ) * (1 - frameEval 𝓕 y (nucleusPolynomial 𝓕 R)) := by
  have h1 := 𝓕.norm_sq (y - R)
  have h2 := 𝓕.norm_sq R
  have h3 : ((‖R‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by simpa using hR
  obtain ⟨e0, e1, e2⟩ := frameEval_X (𝓕 := 𝓕) y
  rw [h1, nucleusPolynomial]
  simp only [map_mul, map_add, map_sub, frameEval_C, e0, e1, e2]
  generalize ((‖R‖ ^ 2 : ℝ) : ℂ) = ρ at h2 h3
  simp only [Frame.ξ, Frame.η, Frame.t, linearForm_sub] at h2 ⊢
  field_simp
  linear_combination -h2

lemma constantCoeff_nucleusPolynomial (R : R3) :
    MvPolynomial.constantCoeff (nucleusPolynomial 𝓕 R) = 0 := by
  simp [nucleusPolynomial]

section Coefficients

open MvPolynomial

variable (P : MvPolynomial (Fin 3) ℂ)

lemma coeff_X_zero_mul (b d : ℕ) : (X 0 * P).coeff (expo 0 b d) = 0 := by
  rw [coeff_X_mul', ite_eq_right]; simp [expo]

lemma coeff_X_one_mul_zero (d : ℕ) : (X 1 * P).coeff (expo 0 0 d) = 0 := by
  rw [coeff_X_mul', ite_eq_right]; simp [expo]

lemma coeff_X_one_mul (b d : ℕ) : (X 1 * P).coeff (expo 0 (b + 1) d) = P.coeff (expo 0 b d) := by
  rw [show expo 0 (b + 1) d = Finsupp.single 1 1 + expo 0 b d by
    simp only [expo, Finsupp.single_add]; abel, coeff_X_mul]

lemma coeff_X_two_mul_zero (b : ℕ) : (X 2 * P).coeff (expo 0 b 0) = 0 := by
  rw [coeff_X_mul', ite_eq_right]; simp [expo]

lemma coeff_X_two_mul (b d : ℕ) : (X 2 * P).coeff (expo 0 b (d + 1)) = P.coeff (expo 0 b d) := by
  rw [show expo 0 b (d + 1) = Finsupp.single 2 1 + expo 0 b d by
    simp only [expo, Finsupp.single_add]; abel, coeff_X_mul]

lemma coeff_X_two_mul_one (b : ℕ) : (X 2 * P).coeff (expo 0 b 1) = P.coeff (expo 0 b 0) :=
  coeff_X_two_mul P b 0

/-- The first coefficients of the powers of `z`. -/
lemma coeff_nucleusPolynomial_pow (R : R3) (n : ℕ) : ∀ b,
    (nucleusPolynomial 𝓕 R ^ n).coeff (expo 0 b 0) =
      (if b = n then (𝓕.ξ R / (‖R‖ ^ 2 : ℝ)) ^ b else 0) ∧
    (nucleusPolynomial 𝓕 R ^ n).coeff (expo 0 b 1) =
      if b + 1 = n then n * (𝓕.ξ R / (‖R‖ ^ 2 : ℝ)) ^ b * (2 * 𝓕.t R / (‖R‖ ^ 2 : ℝ)) else 0 := by
  induction n with
  | zero =>
    intro b
    rw [pow_zero, coeff_one, coeff_one]
    have h1 : ∀ d, 0 = expo 0 b d ↔ b = 0 ∧ d = 0 := fun d => by
      rw [expo_inj]; simp [eq_comm]
    simp only [h1]
    refine ⟨?_, by simp⟩
    rcases b with _ | b <;> simp
  | succ n ih =>
    intro b
    have h1 : nucleusPolynomial 𝓕 R ^ (n + 1) = C ((‖R‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        (X 0 * ((C (𝓕.η R) - X 1) * nucleusPolynomial 𝓕 R ^ n) +
          C (𝓕.ξ R) * (X 1 * nucleusPolynomial 𝓕 R ^ n) +
          X 2 * (C (2 * 𝓕.t R) * nucleusPolynomial 𝓕 R ^ n -
            X 2 * nucleusPolynomial 𝓕 R ^ n)) := by
      rw [pow_succ]
      nth_rw 2 [nucleusPolynomial]
      ring
    rw [h1]
    simp only [coeff_C_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub, coeff_X_zero_mul,
      coeff_X_two_mul_zero, coeff_X_two_mul_one]
    rcases b with _ | b
    · simp only [coeff_X_one_mul_zero, (ih 0).1]
      refine ⟨by simp, ?_⟩
      rcases n with _ | n
      · simp; ring
      · simp
    · simp only [coeff_X_one_mul, (ih b).1, (ih (b + 1)).1, (ih b).2, zero_add]
      refine ⟨?_, ?_⟩
      · by_cases h : b = n
        · simp only [h, ite_true, add_zero, pow_succ]; ring
        · simp [h]
      · by_cases h : b + 1 = n
        · subst h
          simp only [ite_true, sub_zero, pow_succ]
          push_cast
          ring
        · simp [h]

end Coefficients

/-- The powers of the distance to a nucleus at `R ≠ 0`. -/
lemma hasExpansion_inv_pow {R : R3} (hr : 0 < r) (hR : 4 * r ≤ ‖R‖) (n : ℕ) {c : ℕ → ℝ}
    (hc : ∀ K : ℕ, ∃ C, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 3 / 4 →
      |1 / (1 - x) ^ (n / 2 : ℝ) - ∑ n ∈ Finset.range K, c n * x ^ n| ≤ C * |x| ^ K)
    (q : MvPolynomial (Fin 3) ℂ) :
    HasExpansion 𝓕 r (fun y => frameEval 𝓕 y q * ((‖y - R‖⁻¹ ^ n : ℝ) : ℂ)) fun a b d =>
      ∑ m ∈ Finset.range (a + b + d + 1), ((c m * ‖R‖⁻¹ ^ n : ℝ) : ℂ) *
        (q * nucleusPolynomial 𝓕 R ^ m).coeff (expo a b d) := by
  have hR0 : 0 < ‖R‖ := by linarith
  refine hasExpansion_series hr.le (constantCoeff_nucleusPolynomial R) fun K => ?_
  obtain ⟨C, hC, h⟩ := hc K
  refine ⟨‖R‖⁻¹ ^ n * (C * (3 * ‖R‖⁻¹) ^ K), by positivity, fun y hy => ?_⟩
  set x : ℝ := 1 - (‖y - R‖ / ‖R‖) ^ 2 with hx
  have hz : frameEval 𝓕 y (nucleusPolynomial 𝓕 R) = (x : ℂ) := by
    have h1 := norm_sub_sq_eq (𝓕 := 𝓕) (norm_pos_iff.1 hR0) y
    have h2 : ((‖R‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hR0 2).ne'
    have h3 : ((‖y - R‖ ^ 2 : ℝ) : ℂ) = ((‖R‖ ^ 2 : ℝ) : ℂ) * (1 - (x : ℂ)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, hx]
      congr 1
      field_simp
      ring
    have h4 := mul_left_cancel₀ h2 (h1.symm.trans h3)
    linear_combination -h4
  have b1 : ‖y - R‖ ≤ ‖y‖ + ‖R‖ := norm_sub_le _ _
  have b2 : ‖R‖ ≤ ‖y‖ + ‖y - R‖ := by
    have := norm_sub_le y (y - R)
    simpa using this
  have hy0 := norm_nonneg y
  have hx1 : |x| ≤ 9 / 4 * (‖y‖ / ‖R‖) := by
    have e1 : x = (‖R‖ - ‖y - R‖) * (‖R‖ + ‖y - R‖) / ‖R‖ ^ 2 := by rw [hx]; field_simp; ring
    rw [e1, abs_div, abs_mul, abs_of_pos (pow_pos hR0 2), div_le_iff₀ (pow_pos hR0 2)]
    calc _ ≤ ‖y‖ * (9 / 4 * ‖R‖) := by
          refine mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (abs_nonneg _) hy0
          rw [abs_of_nonneg (by positivity)]; linarith
      _ = _ := by field_simp
  have hx2 : |x| ≤ 3 / 4 := by
    refine hx1.trans ?_
    have : ‖y‖ / ‖R‖ ≤ 1 / 4 := by rw [div_le_iff₀ hR0]; linarith
    linarith
  have hx3 : ‖y - R‖⁻¹ ^ n = ‖R‖⁻¹ ^ n * (1 / (1 - x) ^ (n / 2 : ℝ)) := by
    have e1 : 1 - x = (‖y - R‖ / ‖R‖) ^ 2 := by rw [hx]; ring
    have e2 : 0 ≤ ‖y - R‖ / ‖R‖ := by positivity
    rw [e1, ← Real.rpow_natCast (‖y - R‖ / ‖R‖) 2, ← Real.rpow_mul e2]
    rw [show ((2 : ℕ) : ℝ) * (n / 2) = n by push_cast; ring, Real.rpow_natCast, div_pow,
      one_div_div, inv_pow, inv_pow]
    field_simp
  rw [hz, hx3]
  have h1 : (((‖R‖⁻¹ ^ n * (1 / (1 - x) ^ (n / 2 : ℝ)) : ℝ)) : ℂ) - ∑ m ∈ Finset.range K,
      ((c m * ‖R‖⁻¹ ^ n : ℝ) : ℂ) * (x : ℂ) ^ m = ((‖R‖⁻¹ ^ n * (1 / (1 - x) ^ (n / 2 : ℝ) -
        ∑ m ∈ Finset.range K, c m * x ^ m) : ℝ) : ℂ) := by
    rw [mul_sub, Finset.mul_sum]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
    mul_assoc, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ((h x hx2).trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hx1.trans ?_) _) hC
  have : 0 ≤ ‖y‖ / ‖R‖ := by positivity
  calc _ ≤ 3 * (‖y‖ / ‖R‖) := by linarith
    _ = _ := by ring

end MolecularGround
