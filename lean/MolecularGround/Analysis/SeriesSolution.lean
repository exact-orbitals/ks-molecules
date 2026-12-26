module

public import MolecularGround.Analysis.SeriesTransform
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries

/-!
# The transform of a solution

Let `h` be a closed operator, and let the series `F` solve `(∂/∂s + h - b) F = -S`. If `S` has a
transform, `F` has one too.
-/

open Filter Topology Metric
open scoped Nat Real

@[expose] public noncomputable section

namespace MolecularGround

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The equation `(h - L) u = g`, where the closed operator `h` is given by functionals:
`h u = f` means `ξ i u = χ i f` for all `i`. -/
def Solves (ξ χ : ι → E →L[ℂ] ℂ) (L : ℂ) (u g : E) : Prop := ∀ i, ξ i u = χ i (g + L • u)

/-- `R` is a reduced inverse of `h - L`, and `P` is the projection to the kernel of `h - L`. -/
structure IsReducedInverse (ξ χ : ι → E →L[ℂ] ℂ) (L : ℂ) (P R : E →L[ℂ] E) : Prop where
  eq_zero : ∀ u g, Solves ξ χ L u g → P g = 0
  eq_add : ∀ u g, Solves ξ χ L u g → u = P u + R g
  comp : ∀ u, R (P u) = 0

namespace Solves

variable {ξ χ : ι → E →L[ℂ] ℂ} {L L' : ℂ} {u g g' : E}

theorem shift (h : Solves ξ χ L u g) (hL : g + L • u = g' + L' • u) : Solves ξ χ L' u g' :=
  fun i => by rw [h i, hL]

theorem hasSum {κ : Type*} {f f' : κ → E} (hu : HasSum f u) (hg : HasSum f' g)
    (h : ∀ k, Solves ξ χ L (f k) (f' k)) : Solves ξ χ L u g := fun i =>
  ((hu.mapL (ξ i)).congr_fun fun k => (h k i).symm).unique ((hg.add (hu.const_smul L)).mapL (χ i))

theorem smul (h : Solves ξ χ L u g) (c : ℂ) : Solves ξ χ L (c • u) (c • g) := fun i => by
  rw [map_smul, h i, ← map_smul, smul_add, smul_comm]

theorem add {u' : E} (h : Solves ξ χ L u g) (h' : Solves ξ χ L u' g') :
    Solves ξ χ L (u + u') (g + g') := fun i => by
  rw [map_add, h i, h' i, ← map_add, smul_add, add_add_add_comm]

theorem sum {κ : Type*} {f f' : κ → E} (s : Finset κ) (h : ∀ k ∈ s, Solves ξ χ L (f k) (f' k)) :
    Solves ξ χ L (∑ k ∈ s, f k) (∑ k ∈ s, f' k) := fun i => by
  rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun k hk => h k hk i

end Solves

/-! ### The growth of the coefficients -/

/-- The sum of the norms of the coefficients of one power of `s`. -/
def coeffNorm (A : ℕ) (F : ℕ → E) : ℝ := ∑ a ∈ Finset.range A, ‖F a‖

omit [NormedSpace ℂ E] in
theorem coeffNorm_nonneg (A : ℕ) (F : ℕ → E) : 0 ≤ coeffNorm A F :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [NormedSpace ℂ E] in
theorem sum_mul_norm_succ_le {A : ℕ} {F : ℕ → E} (hF : F A = 0) :
    ∑ a ∈ Finset.range A, ((a : ℝ) + 1) * ‖F (a + 1)‖ ≤ A * coeffNorm A F := by
  have h1 := Finset.sum_range_succ (fun a : ℕ => (a : ℝ) * ‖F a‖) A
  rw [Finset.sum_range_succ', hF] at h1
  simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, zero_mul, add_zero, norm_zero,
    mul_zero] at h1
  rw [h1, coeffNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Finset.mem_range.1 ha).le) (norm_nonneg _)

theorem norm_seriesDeriv_le (F : ℤ → ℕ → E) (k : ℤ) (a : ℕ) :
    ‖seriesDeriv 0 F k a‖ ≤
      |(k : ℝ) / 2 + 1| * ‖F (k + 2) a‖ + ((a : ℝ) + 1) * ‖F (k + 2) (a + 1)‖ := by
  rw [seriesDeriv, zero_smul, sub_zero]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul]
  congr 2
  · rw [show (k : ℂ) / 2 + 1 = (((k : ℝ) / 2 + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  · rw [show (a : ℂ) + 1 = ((a + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring

variable {ξ χ : ι → E →L[ℂ] ℂ} {b : ℂ} {P R : E →L[ℂ] E} {F S : ℤ → ℕ → E} {A : ℕ} {μ : ℝ}

/-- One step of the recursion for the coefficients. -/
theorem coeffNorm_le (hR : IsReducedInverse ξ χ b P R) (hF : ∀ k, ∀ a ≥ A, F k a = 0)
    (h : ∀ k a, Solves ξ χ b (F k a) (-seriesDeriv 0 F k a - S k a)) (k : ℤ) {q : ℝ} (hq : 0 < q)
    (hk : A + q ≤ |(k : ℝ) / 2|) :
    coeffNorm A (F k) ≤ ‖P‖ * coeffNorm A (S (k - 2)) / q +
      ‖R‖ * ((|(k : ℝ) / 2 + 1| + A) * coeffNorm A (F (k + 2)) + coeffNorm A (S k)) := by
  have h1 : coeffNorm A (fun a => P (F k a)) ≤ ‖P‖ * coeffNorm A (S (k - 2)) / q := by
    have h2 : ∀ a, |(k : ℝ) / 2| * ‖P (F k a)‖ ≤
        ((a : ℝ) + 1) * ‖P (F k (a + 1))‖ + ‖P‖ * ‖S (k - 2) a‖ := fun a => by
      have h3 := hR.eq_zero _ _ (h (k - 2) a)
      rw [seriesDeriv, zero_smul, sub_zero, sub_add_cancel] at h3
      simp only [map_sub, map_neg, map_add, map_smul] at h3
      have h4 : ((k : ℂ) / 2) • P (F k a) =
          -(((a : ℂ) + 1) • P (F k (a + 1))) - P (S (k - 2) a) := by
        have h5 : (((k - 2 : ℤ) : ℂ) / 2 + 1) = (k : ℂ) / 2 := by push_cast; ring
        rw [h5] at h3
        rw [← sub_eq_zero, ← neg_eq_zero, ← h3]
        abel
      have h5 := congrArg norm h4
      rw [norm_smul, show (k : ℂ) / 2 = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at h5
      rw [h5]
      refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (P.le_opNorm _))
      rw [norm_neg, norm_smul, show (a : ℂ) + 1 = ((a + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      push_cast
      ring
    have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range A) => h2 a
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    have h4 := sum_mul_norm_succ_le (A := A) (F := fun a => P (F k a)) (by simp [hF k A le_rfl])
    rw [le_div_iff₀ hq]
    have h5 := mul_le_mul_of_nonneg_right hk (coeffNorm_nonneg A fun a => P (F k a))
    simp only [coeffNorm] at h3 h4 h5 ⊢
    linarith
  have h2 : coeffNorm A (fun a => R (-seriesDeriv 0 F k a - S k a)) ≤
      ‖R‖ * ((|(k : ℝ) / 2 + 1| + A) * coeffNorm A (F (k + 2)) + coeffNorm A (S k)) := by
    calc _ ≤ ∑ a ∈ Finset.range A, ‖R‖ * (|(k : ℝ) / 2 + 1| * ‖F (k + 2) a‖ +
          ((a : ℝ) + 1) * ‖F (k + 2) (a + 1)‖ + ‖S k a‖) :=
          Finset.sum_le_sum fun a _ => (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le
              (norm_seriesDeriv_le F k a)) le_rfl)) (norm_nonneg _))
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have := sum_mul_norm_succ_le (hF (k + 2) A le_rfl)
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simp only [coeffNorm] at this ⊢
        linarith
  refine le_trans ?_ (add_le_add h1 h2)
  rw [coeffNorm, coeffNorm, coeffNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  conv_lhs => rw [hR.eq_add _ _ (h k a)]
  exact norm_add_le _ _

/-- The coefficients of a solution grow at most as fast as the bound for the source. -/
theorem exists_growth (hR : IsReducedInverse ξ χ b P R) (hμ : 0 < μ) (hRμ : 16 * μ * ‖R‖ ≤ 1)
    (hF : ∀ k, ∀ a ≥ A, F k a = 0)
    (hSg : ∀ k : ℤ, ∃ C : ℝ, ∀ (m : ℕ) (a : ℕ), ‖S (k - 2 * m) a‖ ≤ C * m ! / (4 * μ) ^ m)
    (h : ∀ k a, Solves ξ χ b (F k a) (-seriesDeriv 0 F k a - S k a)) (k : ℤ) :
    ∃ C : ℝ, ∀ (m : ℕ) (a : ℕ), ‖F (k - 2 * m) a‖ ≤ C * m ! / (4 * μ) ^ m := by
  obtain ⟨C, hC⟩ := hSg k
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0)
  have hs : ∀ m : ℕ, coeffNorm A (S (k - 2 * m)) ≤ A * (C * m ! / (4 * μ) ^ m) := fun m => by
    calc _ ≤ ∑ _a ∈ Finset.range A, C * m ! / (4 * μ) ^ m := Finset.sum_le_sum fun a _ => hC m a
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (|(k : ℝ)| + 2 * A + 1)
  suffices hv : ∀ m ≥ m₀, coeffNorm A (F (k - 2 * (m + 1 : ℕ))) * (4 * μ) ^ (m + 1) / (m + 1)! ≤
      (‖P‖ * (A * C) / μ + ‖R‖ * (A * C)) +
        coeffNorm A (F (k - 2 * m)) * (4 * μ) ^ m / m ! / 2 by
    obtain ⟨B, hB⟩ := exists_bound_of_le_add_half (R := 0)
      (v := fun _ m => coeffNorm A (F (k - 2 * m)) * (4 * μ) ^ m / m !)
      (fun m => continuous_const) (fun _ _ => hv)
    refine ⟨B, fun m a => ?_⟩
    have h1 := hB 0 (by simp) m
    have hm : (0 : ℝ) < m ! := by positivity
    rw [div_le_iff₀ hm, ← le_div_iff₀ (by positivity)] at h1
    refine le_trans ?_ h1
    by_cases ha : a < A
    · exact Finset.single_le_sum (f := fun a => ‖F (k - 2 * m) a‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 ha)
    · rw [hF _ a (not_lt.1 ha), norm_zero]
      exact coeffNorm_nonneg _ _
  intro m hm
  have hm' : |(k : ℝ)| + 2 * A + 1 ≤ m := hm₀.trans (by exact_mod_cast hm)
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hk := neg_abs_le (k : ℝ)
  have hk' := le_abs_self (k : ℝ)
  have h1 := coeffNorm_le hR hF h (k - 2 * ((m + 1 : ℕ) : ℤ)) (q := ((m : ℝ) + 1) / 2)
    (by positivity) (by
      push_cast
      rw [abs_of_nonpos (by linarith)]
      linarith)
  have e1 : k - 2 * ((m + 1 : ℕ) : ℤ) - 2 = k - 2 * ((m + 2 : ℕ) : ℤ) := by push_cast; ring
  have e2 : k - 2 * ((m + 1 : ℕ) : ℤ) + 2 = k - 2 * (m : ℤ) := by push_cast; ring
  rw [e1, e2] at h1
  have h2 : |((k - 2 * ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2 + 1| + A ≤ 2 * (m + 1) := by
    push_cast
    rw [abs_of_nonpos (by linarith)]
    linarith
  set f := coeffNorm A (F (k - 2 * (m : ℤ)))
  have hf : 0 ≤ f := coeffNorm_nonneg _ _
  have h3 : coeffNorm A (F (k - 2 * ((m + 1 : ℕ) : ℤ))) ≤
      ‖P‖ * (A * (C * (m + 2)! / (4 * μ) ^ (m + 2))) / (((m : ℝ) + 1) / 2) +
        ‖R‖ * (2 * (m + 1) * f + A * (C * (m + 1)! / (4 * μ) ^ (m + 1))) := by
    refine h1.trans ?_
    gcongr
    · exact hs (m + 2)
    · exact hs (m + 1)
  have h4 : (0 : ℝ) < m ! := by positivity
  calc _ ≤ (‖P‖ * (A * (C * (m + 2)! / (4 * μ) ^ (m + 2))) / (((m : ℝ) + 1) / 2) +
        ‖R‖ * (2 * (m + 1) * f + A * (C * (m + 1)! / (4 * μ) ^ (m + 1)))) *
          (4 * μ) ^ (m + 1) / (m + 1)! := by gcongr
    _ = ‖P‖ * (A * C) / μ * ((m + 2) / (2 * (m + 1))) + ‖R‖ * (A * C) +
        (16 * μ * ‖R‖) * (f * (4 * μ) ^ m / m !) / 2 := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast
      field_simp
      ring
    _ ≤ ‖P‖ * (A * C) / μ * 1 + ‖R‖ * (A * C) + 1 * (f * (4 * μ) ^ m / m !) / 2 := by
      gcongr
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    _ = _ := by ring

/-! ### The sums along the path -/

variable [CompleteSpace E]

/-- A series of entire functions that has a bound on every ball converges to an entire function. -/
theorem differentiable_tsum {κ : Type*} {f : κ → ℂ → E} (hf : ∀ k, Differentiable ℂ (f k))
    (h : ∀ r : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k z, ‖z‖ < r → ‖f k z‖ ≤ u k) :
    Differentiable ℂ (fun z => ∑' k, f k z) ∧ ∀ z, HasSum (fun k => f k z) (∑' k, f k z) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · obtain ⟨u, hu, hf'⟩ := h (‖z‖ + 1)
    exact (Complex.differentiableOn_tsum_of_summable_norm hu (fun k => (hf k).differentiableOn)
      isOpen_ball (fun k w hw => hf' k w (by simpa using hw))).differentiableAt
      (isOpen_ball.mem_nhds (by simp : z ∈ ball (0 : ℂ) (‖z‖ + 1)))
  · obtain ⟨u, hu, hf'⟩ := h (‖z‖ + 1)
    exact (hu.of_norm_bounded fun k => hf' k z (by linarith)).hasSum

theorem summable_of_le (K : ℤ) (C : ℝ) :
    Summable fun k : ℤ => if k ≤ K then C * (3 / 4 : ℝ) ^ ((K - k).toNat / 2) else 0 := by
  rw [← (Equiv.subLeft K).summable_iff]
  have h1 : Summable fun n : ℕ => (3 / 4 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nat_of_neg ?_ ?_
  · have h2 : Summable fun n : ℕ => (3 / 4 : ℝ) ^ (n / 2) :=
      (HasSum.even_add_odd (f := fun n : ℕ => (3 / 4 : ℝ) ^ (n / 2))
        (by simpa using h1.hasSum) (by
          have : ∀ k, (2 * k + 1) / 2 = k := by omega
          simpa [this] using h1.hasSum)).summable
    refine (h2.mul_left C).congr fun n => ?_
    simp
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have : 0 < n := by simpa [Nat.pos_iff_ne_zero] using hn
    simp [this.ne']

/-- The sum at the start of the path. -/
theorem exists_start {x : ℂ} (hx : x ≠ 0) (hK : ∃ K : ℤ, ∀ k > K, ∀ a, F k a = 0)
    (hF : ∀ k : ℤ, ∃ C : ℝ, ∀ (m : ℕ) (a : ℕ), ‖F (k - 2 * m) a‖ ≤ C * m ! / (4 * ‖x‖) ^ m) :
    ∃ h : ℂ → E, Differentiable ℂ h ∧ ∀ z : ℂ, HasSum (fun k : ℤ => ∑ a ∈ Finset.range A,
      powerKernel x a (z - k / 2) • F k a) (h z) := by
  obtain ⟨K, hK⟩ := hK
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨_, differentiable_tsum (fun k => ?_) fun r => ?_⟩
  · have := fun a => differentiable_powerKernel hx a
    fun_prop
  choose C hC using fun a => exists_powerKernel_le hx (r + ‖(K : ℂ) / 2‖ + 1) a
  choose D hD using hF
  have hD0 : ∀ k, 0 ≤ D k := fun k => by simpa using (norm_nonneg _).trans (hD k 0 0)
  refine ⟨_, summable_of_le K (∑ a ∈ Finset.range A, |C a| * (D K + D (K - 1))), fun k z hz => ?_⟩
  split_ifs with hk
  swap
  · simp [hK k (not_le.1 hk)]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ => ?_
  obtain ⟨m, i, hi, hm⟩ : ∃ m i : ℕ, i < 2 ∧ (K - k).toNat = 2 * m + i :=
    ⟨(K - k).toNat / 2, (K - k).toNat % 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod _ _).symm⟩
  have hk1 : k = K - i - 2 * m := by omega
  have hw : z - (k : ℂ) / 2 = z - K / 2 + i / 2 + m := by rw [hk1]; push_cast; ring
  have h1 : ‖z - (K : ℂ) / 2 + i / 2‖ ≤ r + ‖(K : ℂ) / 2‖ + 1 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith)) ?_)
    rw [norm_div, Complex.norm_natCast, Complex.norm_ofNat]
    have : (i : ℝ) < 2 := by exact_mod_cast hi
    linarith
  have h2 : ‖F k a‖ ≤ (D K + D (K - 1)) * m ! / (4 * ‖x‖) ^ m := by
    have h3 : D (K - i) ≤ D K + D (K - 1) := by
      interval_cases i
      · simpa using hD0 (K - 1)
      · simpa using hD0 K
    rw [hk1]
    refine (hD (K - i) m a).trans ?_
    gcongr
  have h3 : (K - k).toNat / 2 = m := by omega
  rw [h3, norm_smul, hw]
  calc _ ≤ (|C a| * (3 * ‖x‖) ^ m / m !) * ((D K + D (K - 1)) * m ! / (4 * ‖x‖) ^ m) := by
        gcongr
        refine (hC a _ h1 m).trans ?_
        gcongr
        exact le_abs_self _
    _ = _ := by
      rw [div_pow, mul_pow, mul_pow]
      have : (m ! : ℝ) ≠ 0 := by positivity
      field_simp

omit [CompleteSpace E] in
/-- The bound at one point of the path. -/
theorem hasGrowth_of_le {p : JumpPath} {h hS : ℂ → E} (hh : Differentiable ℂ h)
    (hSg : HasGrowth Set.univ p.growth hS)
    (hle : ∀ z, 4 * p.radius * ‖h z‖ ≤ ‖z • h (z + 1) + hS z‖) :
    HasGrowth Set.univ p.growth h := fun r => by
  have hr := p.radius_pos
  obtain ⟨C, hC⟩ := hSg r
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge r
  obtain ⟨B, hB⟩ := exists_bound_of_le_add_half (R := r) (m₀ := m₀) (C := |C| / (4 * p.radius))
    (v := fun z m => ‖h (z - m)‖ * p.radius ^ m / m !)
    (fun m => by have := hh.continuous; fun_prop) (fun z hz m hm => by
      have hm' : r ≤ m := hm₀.trans (by exact_mod_cast hm)
      have h1 := hle (z - (m + 1 : ℕ))
      rw [show z - ((m + 1 : ℕ) : ℂ) + 1 = z - m by push_cast; ring] at h1
      have h2 : ‖z - ((m + 1 : ℕ) : ℂ)‖ ≤ 2 * (m + 1) := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_natCast]
        push_cast
        linarith
      have h3 : ‖hS (z - (m + 1 : ℕ))‖ ≤ |C| * p.growth (m + 1) :=
        (hC z (Set.mem_univ z) hz (m + 1)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (p.growth_nonneg _))
      have h4 : ‖h (z - (m + 1 : ℕ))‖ ≤
          (2 * (m + 1) * ‖h (z - m)‖ + |C| * p.growth (m + 1)) / (4 * p.radius) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        refine h1.trans ((norm_add_le _ _).trans (add_le_add ?_ h3))
        rw [norm_smul]
        gcongr
      have h5 : (0 : ℝ) < m ! := by positivity
      calc _ ≤ (2 * (m + 1) * ‖h (z - m)‖ + |C| * p.growth (m + 1)) / (4 * p.radius) *
            p.radius ^ (m + 1) / (m + 1)! := by gcongr
        _ = _ := by
          rw [JumpPath.growth, Nat.factorial_succ]
          push_cast
          field_simp
          ring)
  refine ⟨B, fun z _ hz m => ?_⟩
  have h1 := hB z hz m
  have hm : (0 : ℝ) < m ! := by positivity
  rwa [div_le_iff₀ hm, ← le_div_iff₀ (by positivity), mul_div_assoc] at h1

/-- The transforms after a step of length `d`. -/
def pathSum (d : ℂ) (h : ℂ → E) (z : ℂ) : E := ∑' m : ℕ, (d ^ m / m !) • h (z - m)

/-- A step of the path that is short compared with the radius. -/
theorem HasGrowth.hasSum {p : JumpPath} {h : ℂ → E} (hh : Differentiable ℂ h)
    (hg : HasGrowth Set.univ p.growth h) : Differentiable ℂ (pathSum p.step h) ∧
      ∀ z, HasSum (fun m : ℕ => (p.step ^ m / m !) • h (z - m)) (pathSum p.step h z) := by
  have hr := p.radius_pos
  refine differentiable_tsum (fun m => by fun_prop) fun r => ?_
  obtain ⟨C, hC⟩ := hg r
  refine ⟨fun m => |C| * (1 / 2) ^ m, summable_geometric_two.mul_left _, fun m z hz => ?_⟩
  have h1 : ‖h (z - m)‖ ≤ |C| * p.growth m := (hC z (Set.mem_univ z) hz.le m).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (p.growth_nonneg _))
  have h2 : ‖p.step‖ ≤ p.radius / 2 := by linarith [p.norm_step]
  rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  calc _ ≤ (p.radius / 2) ^ m / m ! * (|C| * p.growth m) := by gcongr
    _ = _ := by
      have : (m ! : ℝ) ≠ 0 := by positivity
      beta_reduce
      rw [JumpPath.growth, div_pow, div_pow, one_pow]
      field_simp

theorem norm_sub_mul_le {r n : ℝ} {z : ℂ} (hz : 4 < z.re) (hr : ‖z‖ ≤ r) (hn : r ^ 2 + 4 ≤ n) :
    ‖z - n‖ * (n + 1) ^ 2 ≤ n ^ 2 * (n - 1) := by
  have h0 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h1 : r ≤ n := by nlinarith [sq_nonneg (r - 1 / 2)]
  have h2 : ‖z - n‖ ≤ n - 7 / 2 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have h3 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
    rw [Complex.sq_norm, Complex.normSq_apply] at h3 ⊢
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith
  calc _ ≤ (n - 7 / 2) * (n + 1) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith

/-- The recursion at the last point of the path before its end. -/
theorem exists_lastGrowth_le {p : JumpPath} {f s : ℂ → ℝ} {c : ℝ} (hc : 4 ≤ c) (hf : Continuous f)
    (hf0 : ∀ z, 0 ≤ f z)
    (hs : ∀ r : ℝ, ∃ C : ℝ, ∀ z, c - 1 < z.re → ‖z‖ ≤ r → ∀ m : ℕ, s (z - m) ≤ C * p.lastGrowth m)
    (h : ∀ z, ‖p.start‖ * f z ≤ ‖z‖ * f (z + 1) + s z) (r : ℝ) :
    ∃ C : ℝ, ∀ z, c < z.re → ‖z‖ ≤ r → ∀ m : ℕ, f (z - m) ≤ C * p.lastGrowth m := by
  have hμ : 0 < ‖p.start‖ := norm_pos_iff.2 p.start_ne
  obtain ⟨C, hC⟩ := hs (r + 1)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (r ^ 2 + 4)
  obtain ⟨B, hB⟩ := exists_bound_of_le_max (S := {z | c < z.re}) (R := r) (m₀ := m₀) (C := 4 * |C|)
    (v := fun z m => f (z - m) * (‖p.start‖ ^ m * (m + 1) ^ 2) / m !)
    (fun m => by fun_prop) (fun z hz hr m hm => by
      have hm' : r ^ 2 + 4 ≤ (m : ℝ) + 1 := by
        have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have h1 := h (z - (m + 1 : ℕ))
      rw [show z - ((m + 1 : ℕ) : ℂ) + 1 = z - m by push_cast; ring] at h1
      have h2 := norm_sub_mul_le (hc.trans_lt hz) hr hm'
      have h3 : s (z - (m + 1 : ℕ)) ≤ |C| * p.lastGrowth m := by
        have h4 := hC (z - 1) (by simpa using hz) ((norm_sub_le _ _).trans (by simpa using hr)) m
        rw [show z - 1 - (m : ℂ) = z - (m + 1 : ℕ) by push_cast; ring] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (p.lastGrowth_nonneg _))
      set n : ℝ := (m : ℝ) + 1 with hn
      have hn0 : 0 < n := by positivity
      have hn1 : 1 ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h4 : (0 : ℝ) < m ! := by positivity
      have h5 : f (z - (m + 1 : ℕ)) ≤
          (‖z - n‖ * f (z - m) + |C| * p.lastGrowth m) / ‖p.start‖ := by
        rw [le_div_iff₀ hμ, mul_comm]
        refine h1.trans (add_le_add (le_of_eq ?_) h3)
        rw [hn]
        push_cast
        rfl
      calc _ ≤ (‖z - n‖ * f (z - m) + |C| * p.lastGrowth m) / ‖p.start‖ *
            (‖p.start‖ ^ (m + 1) * (n + 1) ^ 2) / (m + 1)! := by
            have h6 : ((m + 1 : ℕ) : ℝ) = n := by rw [hn, Nat.cast_succ]
            rw [h6]
            gcongr
        _ = (‖z - n‖ * (n + 1) ^ 2) * (f (z - m) * ‖p.start‖ ^ m / m !) / n +
            |C| * (n + 1) ^ 2 / (n ^ 2 * n) := by
          rw [JumpPath.lastGrowth, Nat.factorial_succ, ← hn]
          push_cast
          rw [← hn]
          field_simp
          ring
        _ ≤ (n ^ 2 * (n - 1)) * (f (z - m) * ‖p.start‖ ^ m / m !) / n +
            |C| * (4 * n ^ 2) / (n ^ 2 * n) := by
          have := hf0 (z - m)
          gcongr
          nlinarith
        _ = (1 - 1 / n) * (f (z - m) * (‖p.start‖ ^ m * n ^ 2) / m !) + 1 / n * (4 * |C|) := by
          field_simp
        _ ≤ (1 - 1 / n) * max (4 * |C|) (f (z - m) * (‖p.start‖ ^ m * n ^ 2) / m !) +
            1 / n * max (4 * |C|) (f (z - m) * (‖p.start‖ ^ m * n ^ 2) / m !) := by
          have : 1 / n ≤ 1 := by rw [div_le_one hn0]; exact hn1
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        _ = _ := by ring)
  refine ⟨B, fun z hz hr m => ?_⟩
  have h1 := hB z hz hr m
  have hm : (0 : ℝ) < m ! := by positivity
  rwa [div_le_iff₀ hm, ← le_div_iff₀ (by positivity), mul_div_assoc] at h1

omit [CompleteSpace E] in
/-- The bound at the last point of the path before its end, with a reduced inverse at the end. -/
theorem hasLastGrowth_of_solves {p : JumpPath} {h hS : ℂ → E} {L : ℂ} {c : ℝ} (hc : 3 ≤ c)
    (hh : Differentiable ℂ h) (hSg : HasGrowth {z | c < z.re} p.lastGrowth hS)
    (hR : IsReducedInverse ξ χ L P R) (hRμ : 16 * ‖p.start‖ * ‖R‖ ≤ 1)
    (heq : ∀ z, Solves ξ χ L (h z) (-(z • h (z + 1)) - hS z - p.last • h z)) :
    HasGrowth {z | c + 1 < z.re} p.lastGrowth h := by
  have hμ : 0 < ‖p.start‖ := norm_pos_iff.2 p.start_ne
  have h1 : ∀ z, ‖p.start‖ * ‖P (h z)‖ ≤ ‖z‖ * ‖P (h (z + 1))‖ + ‖P‖ * ‖hS z‖ := fun z => by
    have h2 := hR.eq_zero _ _ (heq z)
    rw [map_sub, map_smul, sub_eq_zero] at h2
    rw [← p.norm_last, ← norm_smul, ← h2, map_sub, map_neg, map_smul]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (P.le_opNorm _))
    rw [norm_neg, norm_smul]
  have h2 : ∀ z, ‖p.start‖ * ‖h z - P (h z)‖ ≤
      ‖z‖ * ‖h (z + 1) - P (h (z + 1))‖ + ‖hS z‖ := fun z => by
    have h3 : ∀ u, R (u - P u) = R u := fun u => by rw [map_sub, hR.comp, sub_zero]
    have h4 : h z - P (h z) = -(z • R (h (z + 1) - P (h (z + 1)))) - R (hS z) -
        p.last • R (h z - P (h z)) := by
      rw [h3, h3, sub_eq_iff_eq_add']
      conv_lhs => rw [hR.eq_add _ _ (heq z)]
      simp only [map_sub, map_neg, map_smul]
    have h5 : ‖h z - P (h z)‖ ≤ ‖R‖ * (‖z‖ * ‖h (z + 1) - P (h (z + 1))‖ + ‖hS z‖ +
        ‖p.start‖ * ‖h z - P (h z)‖) := by
      conv_lhs => rw [h4]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      rw [norm_neg, norm_smul, norm_smul, p.norm_last]
      have h6 := mul_le_mul_of_nonneg_left (R.le_opNorm (h (z + 1) - P (h (z + 1)))) (norm_nonneg z)
      have h7 := mul_le_mul_of_nonneg_left (R.le_opNorm (h z - P (h z))) hμ.le
      have h8 := R.le_opNorm (hS z)
      linarith
    have h6 : 0 ≤ ‖z‖ * ‖h (z + 1) - P (h (z + 1))‖ + ‖hS z‖ + ‖p.start‖ * ‖h z - P (h z)‖ := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hRμ h6, mul_nonneg hμ.le (norm_nonneg (h z - P (h z))),
      mul_nonneg (norm_nonneg z) (norm_nonneg (h (z + 1) - P (h (z + 1)))), norm_nonneg (hS z)]
  intro r
  have hh' := hh.continuous
  obtain ⟨C, hC⟩ := exists_lastGrowth_le (p := p) (c := c + 1)
    (f := fun z => ‖P (h z)‖ + ‖h z - P (h z)‖) (s := fun z => (‖P‖ + 1) * ‖hS z‖)
    (by linarith) (by fun_prop) (fun z => by positivity) (fun r => by
      obtain ⟨C, hC⟩ := hSg r
      refine ⟨(‖P‖ + 1) * C, fun z hz hr m => ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC z (by simpa using hz) hr m) (by positivity))
    (fun z => by have := h1 z; have := h2 z; linarith) r
  refine ⟨C, fun z hz hr m => le_trans ?_ (hC z hz hr m)⟩
  simpa using norm_add_le (P (h (z - m))) (h (z - m) - P (h (z - m)))

/-- The sum at the end of the path converges in a half-plane. -/
theorem HasGrowth.hasSum_last {p : JumpPath} {h : ℂ → E} {c : ℝ} (hh : Differentiable ℂ h)
    (hg : HasGrowth {z | c < z.re} p.lastGrowth h) :
    DifferentiableOn ℂ (pathSum p.last h) {z | c < z.re} ∧ ∀ z, c < z.re →
      HasSum (fun m : ℕ => (p.last ^ m / m !) • h (z - m)) (pathSum p.last h z) := by
  have hμ : 0 < ‖p.start‖ := norm_pos_iff.2 p.start_ne
  have hu : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hb : ∀ r, ∃ C : ℝ, ∀ z, c < z.re → ‖z‖ ≤ r → ∀ m : ℕ,
      ‖(p.last ^ m / m !) • h (z - m)‖ ≤ C * (1 / ((m : ℝ) + 1) ^ 2) := fun r => by
    obtain ⟨C, hC⟩ := hg r
    refine ⟨C, fun z hz hr m => ?_⟩
    rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast, p.norm_last]
    calc _ ≤ ‖p.start‖ ^ m / m ! * (C * p.lastGrowth m) := by gcongr; exact hC z hz hr m
      _ = _ := by
        have : (m ! : ℝ) ≠ 0 := by positivity
        rw [JumpPath.lastGrowth]
        field_simp
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨C, hC⟩ := hb (‖z‖ + 1)
    have ho : IsOpen ({z : ℂ | c < z.re} ∩ ball 0 (‖z‖ + 1)) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
    exact ((Complex.differentiableOn_tsum_of_summable_norm (hu.mul_left C) (fun m => by fun_prop) ho
      fun m w hw => hC w hw.1 (mem_ball_zero_iff.1 hw.2).le m).differentiableAt
      (ho.mem_nhds ⟨hz, by simp⟩)).differentiableWithinAt
  · obtain ⟨C, hC⟩ := hb ‖z‖
    exact ((hu.mul_left C).of_norm_bounded fun m => hC z hz le_rfl m).hasSum

/-! ### The extension to all orders -/

/-- A function on a half-plane that is given by its value at `z + 1` extends to the plane. -/
theorem exists_extension {g f : ℂ → E} {T : E →L[ℂ] E} {c : ℝ}
    (hg : DifferentiableOn ℂ g {z | c < z.re}) (hf : Differentiable ℂ f)
    (h : ∀ z : ℂ, c < z.re → g z = T (z • g (z + 1)) + f z) :
    ∃ G : ℂ → E, Differentiable ℂ G ∧ ∀ z : ℂ, c < z.re → G z = g z := by
  have ho : ∀ c : ℝ, IsOpen {z : ℂ | c < z.re} := fun c =>
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : ∀ n : ℕ, ∃ G : ℂ → E, DifferentiableOn ℂ G {z | c - n < z.re} ∧
      ∀ z : ℂ, c < z.re → G z = g z := fun n => by
    induction n with
    | zero => exact ⟨g, by simpa using hg, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨G, hG, hGg⟩ := ih
      refine ⟨fun z => T (z • G (z + 1)) + f z, ?_, fun z hz => ?_⟩
      · have h2 : DifferentiableOn ℂ (fun z => G (z + 1)) {z | c - (n + 1 : ℕ) < z.re} :=
          hG.comp (by fun_prop) fun z hz => by
            simp only [Set.mem_ofPred_eq, Nat.cast_succ, Complex.add_re, Complex.one_re] at hz ⊢
            linarith
        exact (T.differentiable.comp_differentiableOn (differentiableOn_id.smul h2)).add
          hf.differentiableOn
      · beta_reduce
        rw [hGg (z + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith), ← h z hz]
  choose G hG hGg using h1
  have h2 : ∀ (n m : ℕ) (z : ℂ), c - n < z.re → c - m < z.re → G n z = G m z := by
    intro n m z hn hm
    have h3 : ∀ k : ℕ, k = n ∨ k = m →
        AnalyticOnNhd ℂ (G k) {z | max (c - n) (c - m) < z.re} := fun k hk =>
      ((hG k).mono fun z hz => by
        rcases hk with rfl | rfl
        · exact (max_lt_iff.1 (Set.mem_ofPred_eq ▸ hz)).1
        · exact (max_lt_iff.1 (Set.mem_ofPred_eq ▸ hz)).2).analyticOnNhd (ho _)
    have h4 : max (c - n) (c - m) < ((c + 1 : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      refine max_lt ?_ ?_ <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    refine (h3 n (Or.inl rfl)).eqOn_of_preconnected_of_eventuallyEq (h3 m (Or.inr rfl))
      (convex_halfSpace_re_gt _).isPreconnected h4 ?_ (max_lt hn hm)
    filter_upwards [(ho c).mem_nhds (show c < ((c + 1 : ℝ) : ℂ).re by simp)] with w hw
    rw [hGg n w hw, hGg m w hw]
  have h3 : ∀ z : ℂ, c - (⌈c - z.re⌉₊ + 1 : ℕ) < z.re := fun z => by
    push_cast
    linarith [Nat.le_ceil (c - z.re)]
  refine ⟨fun z => G (⌈c - z.re⌉₊ + 1) z, fun z => ?_, fun z hz => hGg _ z hz⟩
  have h4 := ((hG _).differentiableAt ((ho _).mem_nhds (h3 z)))
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [(ho _).mem_nhds (h3 z)] with w hw using h2 _ _ w (h3 w) hw

/-! ### The transform of a solution -/

/-- The path fits to the operator `h`: near its start and near its end there is a reduced inverse,
and between them the inverse is bounded. -/
structure JumpPath.IsAdapted (p : JumpPath) (ξ χ : ι → E →L[ℂ] ℂ) (b : ℂ) : Prop where
  start : ∃ P R, IsReducedInverse ξ χ b P R ∧ 16 * ‖p.start‖ * ‖R‖ ≤ 1
  between : ∀ i ≤ p.length, ∀ u g, Solves ξ χ (b + p.point i) u g → 4 * p.radius * ‖u‖ ≤ ‖g‖
  last : ∃ P R, IsReducedInverse ξ χ (b + p.endpoint) P R ∧ 16 * ‖p.start‖ * ‖R‖ ≤ 1

/-- **The transform of a solution.** -/
theorem IsTransform.exists_of_solves {p : JumpPath} (hp : p.IsAdapted ξ χ b) {hs : ℕ → ℂ → E}
    {HS BS : ℂ → E} {N : ℕ} {c : ℝ} (hS : IsTransform p S hs HS BS A N c)
    (hK : ∃ K : ℤ, ∀ k > K, ∀ a, F k a = 0) (hF : ∀ k, ∀ a ≥ A, F k a = 0)
    (h : ∀ k a, Solves ξ χ b (F k a) (-seriesDeriv 0 F k a - S k a)) :
    ∃ H, HasTransform p F H := by
  have hμ : 0 < ‖p.start‖ := norm_pos_iff.2 p.start_ne
  obtain ⟨P, R, hR, hRμ⟩ := hp.start
  have hFg := exists_growth hR hμ hRμ hF hS.growth h
  obtain ⟨h₀, hd₀, hsum₀⟩ := exists_start (A := A) p.start_ne hK hFg
  let f : ℕ → ℂ → E := fun i => (pathSum p.step)^[i] h₀
  have hf : ∀ i, f (i + 1) = pathSum p.step (f i) := fun i => Function.iterate_succ_apply' _ _ _
  -- the equation at the points of the path
  have hb : ∀ i ≤ p.length, Differentiable ℂ (f i) →
      (∀ z, Solves ξ χ b (f i z) (-orderDeriv (p.point i) (f i) z - hs i z)) →
      HasGrowth Set.univ p.growth (f i) := fun i hi hd heq =>
    hasGrowth_of_le hd (hS.hasGrowth i hi) fun z => by
      have h1 := hp.between i hi (f i z) (-(z • f i (z + 1) + hs i z))
        ((heq z).shift (by rw [orderDeriv]; module))
      rwa [norm_neg] at h1
  have h1 : ∀ i ≤ p.length, Differentiable ℂ (f i) ∧
      ∀ z, Solves ξ χ b (f i z) (-orderDeriv (p.point i) (f i) z - hs i z) := fun i => by
    induction i with
    | zero =>
      refine fun _ => ⟨hd₀, fun z => ?_⟩
      have h2 := hasSum_seriesDeriv p.start_ne hF hsum₀ (z := z)
      rw [show p.point 0 = p.start by simp [JumpPath.point]]
      refine Solves.hasSum (hsum₀ z) (h2.neg.sub (hS.start z)) fun k => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Solves.sum _ fun a _ => ?_
      rw [← smul_neg, ← smul_sub]
      exact (h k a).smul _
    | succ i ih =>
      intro hi
      obtain ⟨hd, heq⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨hd', hsum⟩ := (hb i (Nat.le_of_succ_le hi) hd heq).hasSum hd
      rw [← hf] at hd' hsum
      refine ⟨hd', fun z => ?_⟩
      rw [p.point_succ]
      refine Solves.hasSum (hsum z)
        ((hasSum_orderDeriv (hsum z) (hsum (z + 1))).neg.sub (hS.step i hi z)) fun m => ?_
      rw [← smul_neg, ← smul_sub]
      exact (heq (z - m)).smul _
  -- the end of the path
  obtain ⟨hdM, heqM⟩ := h1 p.length le_rfl
  obtain ⟨P', R', hR', hRμ'⟩ := hp.last
  set c₁ := max c 3 + 1
  have hg : HasGrowth {z | c₁ < z.re} p.lastGrowth (f p.length) :=
    hasLastGrowth_of_solves (le_max_right c 3) hdM
      (hS.hasLastGrowth.mono fun z hz => (le_max_left c 3).trans_lt hz) hR' hRμ' fun z =>
      (heqM z).shift (by rw [orderDeriv, JumpPath.endpoint]; module)
  obtain ⟨hdH, hsumH⟩ := hg.hasSum_last hdM
  set H₀ := pathSum p.last (f p.length)
  have hc₁ : c < c₁ := by
    have := le_max_left c 3
    simp only [c₁]
    linarith
  have hc₁' : 4 ≤ c₁ := by
    have := le_max_right c 3
    simp only [c₁]
    linarith
  have heqH : ∀ z, c₁ < z.re → Solves ξ χ (b + p.endpoint) (H₀ z) (-(z • H₀ (z + 1)) - HS z) :=
    fun z hz => by
      have hz' : c₁ < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
      have h2 : Solves ξ χ b (H₀ z) (-orderDeriv p.endpoint H₀ z - HS z) := by
        refine Solves.hasSum (hsumH z hz) ((hasSum_orderDeriv (hsumH z hz)
          (hsumH (z + 1) hz')).neg.sub (hS.last z (hc₁.trans hz))) fun m => ?_
        rw [← smul_neg, ← smul_sub]
        exact (heqM (z - m)).smul _
      exact h2.shift (by rw [orderDeriv]; module)
  -- the extension
  let s : ℂ → ℂ := fun z => Complex.sin (2 * π * z)
  have hs1 : ∀ z, s (z + 1) = s z := fun z => by
    simp only [s, mul_add, mul_one, Complex.sin_add_two_pi]
  have hs2 : ∀ z, s (z - 1) = s z := fun z => by rw [← hs1 (z - 1), sub_add_cancel]
  have hsd : Differentiable ℂ s := by fun_prop
  have hσ : Differentiable ℂ (dslope s 1) := fun z =>
    ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).2
      hsd.differentiableOn).differentiableAt Filter.univ_mem
  have hσs : ∀ z, (z - 1) * dslope s 1 z = s z := fun z => by
    rw [← smul_eq_mul, sub_smul_dslope, show s 1 = 0 by simp [s, Complex.sin_two_pi], sub_zero]
  have hBS := hS.differentiable_num
  obtain ⟨G, hG, hGg⟩ := exists_extension (g := fun z => s z ^ (N + 1) • (H₀ z - P' (H₀ z)))
    (f := fun z => -(s z • R' (BS z))) (T := -R') (c := c₁)
    ((hsd.pow _).differentiableOn.smul (hdH.sub (P'.differentiable.comp_differentiableOn hdH)))
    (by fun_prop) fun z hz => by
      have h2 := hR'.eq_add _ _ (heqH z hz)
      rw [sub_eq_iff_eq_add'.2 h2, ← hS.eq_num z (Or.inl (hc₁.trans hz)), hs1]
      simp only [map_sub, map_neg, map_smul, neg_apply, hR'.comp, s]
      module
  let B : ℂ → E := fun z => G z - dslope s 1 z • P' (BS (z - 1))
  have hB : ∀ z, c₁ + 1 < z.re → s z ^ (N + 1) • H₀ z = B z := fun z hz => by
    have hz' : c₁ < (z - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have h2 := hR'.eq_zero _ _ (heqH (z - 1) hz')
    rw [sub_add_cancel, map_sub, map_neg, map_smul, sub_eq_zero] at h2
    have h3 : s z ^ (N + 1) • P' (H₀ z) = -(dslope s 1 z • P' (BS (z - 1))) := by
      rw [← hS.eq_num (z - 1) (Or.inl (hc₁.trans hz')), map_smul, ← h2,
        show Complex.sin (2 * π * (z - 1)) = s z from hs2 z, pow_succ, ← hσs z]
      module
    simp only [B]
    rw [hGg z (by linarith), sub_eq_add_neg, ← h3, ← smul_add, sub_add_cancel]
  refine ⟨fun z => if c₁ + 1 < z.re then H₀ z else (s z ^ (N + 1))⁻¹ • B z, f, B, A, N + 1, c₁ + 1,
    hK, hF, hFg, hsum₀, fun i hi => (h1 i hi).1, fun i hi => hb i hi (h1 i hi).1 (h1 i hi).2,
    fun i hi z => ?_, hg.mono fun z hz => (lt_add_one c₁).trans hz, fun z hz => ?_, by fun_prop,
    fun z hz => ?_⟩
  · rw [hf]
    exact ((hb i hi.le (h1 i hi.le).1 (h1 i hi.le).2).hasSum (h1 i hi.le).1).2 z
  · rw [ite_eq_left hz]
    exact hsumH z ((lt_add_one c₁).trans hz)
  · split_ifs with h2
    · exact hB z h2
    · exact smul_inv_smul₀ (pow_ne_zero _ (hz.resolve_left h2)) _

end MolecularGround
