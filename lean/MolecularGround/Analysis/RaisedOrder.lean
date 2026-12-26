module

public import MolecularGround.Analysis.WordWeights

/-!
# From the third order on, all words vanish

If the words have no moments of an order below `n ≥ 2` (in the sense of `weight`), then they have
none of an order below `n + 1` (`WordsVanishBelow.raise`): in the balance of the source, the
coefficients of `ξ^m η^{r+s} t^ε` are multiples of the one of `ξ^{m-s} η^r t^ε`, and some
coefficient of the source is not zero, since the charges are positive (`exists_slope_ne_zero`). So
all words are zero (`WordsVanishBelow.eq_zero`).
-/

open MeasureTheory Filter Topology Set Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r Z b : ℝ} {V : R3 → ℝ} {v w : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {mol : Molecule}
  {u A S : R3 → ℂ} {cb : ℕ → ℝ}

/-- A combination of geometric sequences that is zero from some index on is zero at each ratio. -/
lemma sum_eq_zero_of_powers {ι : Type*} (s : Finset ι) (f z : ι → ℂ) (n : ℕ)
    (h : ∀ m ≥ n, ∑ a ∈ s, f a * z a ^ m = 0) {μ : ℂ} (hμ : μ ≠ 0) :
    ∑ a ∈ s with z a = μ, f a = 0 := by
  classical
  have h1 : ∀ P : Polynomial ℂ, ∑ a ∈ s, f a * (z a ^ n * P.eval (z a)) = 0 := fun P => by
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h2 := h (n + k) (by omega)
    calc _ = P.coeff k * ∑ a ∈ s, f a * z a ^ (n + k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  set P : Polynomial ℂ := ∏ x ∈ (s.image z).erase μ, (Polynomial.X - Polynomial.C x)
  have h2 := h1 P
  have h3 : ∀ a ∈ s, f a * (z a ^ n * P.eval (z a)) =
      if z a = μ then f a * (μ ^ n * P.eval μ) else 0 := fun a ha => by
    split_ifs with h4
    · rw [h4]
    · have : P.eval (z a) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h4, Finset.mem_image_of_mem z ha⟩) (by simp)
      rw [this, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, ← Finset.sum_mul] at h2
  refine (mul_eq_zero.1 h2).resolve_right (mul_ne_zero (pow_ne_zero _ hμ) ?_)
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro x hx
  simpa using sub_ne_zero.2 (Finset.ne_of_mem_erase hx).symm

/-- The charges are positive, so some coefficient of a high order is not zero. -/
lemma exists_slope_ne_zero (hE : HasNucleusExpansion mol 𝓕 r V v S w cb) {a : Fin mol.numNuclei}
    (ha : 𝓕.ξ (mol.position a) ≠ 0) (n : ℕ) : ∃ s, w 0 (n + s) 0 ≠ 0 := by
  by_contra! h
  have ha0 : mol.position a ≠ 0 := fun h0 => ha (by simp [h0, Frame.ξ, linearForm])
  have h1 : ∀ x : R3, x ≠ 0 → ((‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun x hx => by
    exact_mod_cast (pow_pos (norm_pos_iff.2 hx) 2).ne'
  have h2 := sum_eq_zero_of_powers mol.others (fun a => (mol.charge a : ℂ) * ‖mol.position a‖⁻¹)
    (fun a => 𝓕.ξ (mol.position a) / (‖mol.position a‖ ^ 2 : ℝ)) (n + 1) (fun m hm => by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
      have h3 := h s
      rw [hE.coeff_zero] at h3
      have h4 := (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast (hE.pos _).ne')
      rw [show n + 1 + s = n + s + 1 by ring]
      exact_mod_cast h4) (div_ne_zero ha (h1 _ ha0))
  have h3 : (0 : ℝ) < ∑ a' ∈ mol.others with 𝓕.ξ (mol.position a') / (‖mol.position a'‖ ^ 2 : ℝ) =
      𝓕.ξ (mol.position a) / (‖mol.position a‖ ^ 2 : ℝ), mol.charge a' * ‖mol.position a'‖⁻¹ := by
    refine Finset.sum_pos (fun c hc => ?_) ⟨a, ?_⟩
    · have := norm_pos_iff.2 (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2
      have := mol.charge_pos c
      positivity
    · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha0⟩, rfl⟩
  refine h3.ne' ?_
  exact_mod_cast h2

namespace IsLevelZero

variable (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) (h : IsLevelZero mol 𝓕 r Z V N b u)
  {ε n ρ : ℕ} (hε : ε < 2) (hn : N ε = n) (hρ : 2 * ρ + ε = n)
include hV hN h hε hn hρ

/-- The coefficients with more factors `η` come from those of the lowest order. -/
lemma leadingMoment_eq_zero_of_shift (s i : ℕ)
    (h0 : ∀ i', i' + s = i → leadingMoment 𝓕 r N u i' ρ ε 0 = 0) :
    leadingMoment 𝓕 r N u i (ρ + s) ε 0 = 0 := by
  induction s generalizing i with
  | zero => exact h0 i rfl
  | succ s ih =>
    have hs : ((s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s.succ_ne_zero
    cases i with
    | zero =>
      have h1 := h.leadingMoment_recursion hV hN 0 (ρ + (s + 1)) ε
      have h2 : (ε : ℂ) * (ε - 1) = 0 := by interval_cases ε <;> simp
      have h3 : (2 * ((ρ + (s + 1) : ℕ) : ℂ) + ε - N ε) / 2 = (s + 1 : ℕ) := by
        rw [hn, ← hρ]; push_cast; ring
      rw [h3, h2] at h1
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left hs
    | succ i =>
      have h1 := h.leadingMoment_step hV hN (s := s + 1) hε hn (j := ρ + s) (by omega) i
      rw [ih i fun i' hi => h0 i' (by omega), mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left hs

/-- Conversely, no coefficient is lost. -/
lemma leadingMoment_eq_zero_of_shifted (s i : ℕ)
    (h0 : leadingMoment 𝓕 r N u (i + s) (ρ + s) ε 0 = 0) :
    leadingMoment 𝓕 r N u i ρ ε 0 = 0 := by
  induction s with
  | zero => exact h0
  | succ s ih =>
    have h1 := h.leadingMoment_step hV hN (s := s + 1) hε hn (j := ρ + s) (by omega) (i + s)
    rw [show i + s + 1 = i + (s + 1) by ring, show ρ + s + 1 = ρ + (s + 1) by ring, h0,
      mul_zero] at h1
    refine ih ((mul_eq_zero.1 h1.symm).resolve_left ?_)
    exact_mod_cast (by positivity : 2 * (i + s + 1) * (ρ + s + 1) * (2 + 2 * (i + s) + ε + n) ≠ 0)

end IsLevelZero

namespace WordsVanishBelow

variable (hC : Continuum) (hO : OneElectronLevels) (hR : ReducedInverse) (hmol : 0 < mol.numNuclei)
  (hE : HasNucleusExpansion mol 𝓕 r V v S w cb) (hA : ∃ b < 0, IsInLevel mol b A)
include hC hO hR hmol hE hA

/-- **The order can be raised.** -/
theorem raise {n : ℕ} (hn : 2 ≤ n) (h : WordsVanishBelow mol 𝓕 r (weight n) A)
    {a : Fin mol.numNuclei} (ha : 𝓕.ξ (mol.position a) ≠ 0) :
    WordsVanishBelow mol 𝓕 r (weight (n + 1)) A := by
  classical
  have hN := isWeight_weight n
  set ε := n % 2 with hε'
  set ρ := n / 2 with hρ'
  have hε : ε < 2 := Nat.mod_lt _ two_pos
  have hεn : (ε + n) % 2 = 0 := by omega
  have hρ : 2 * ρ + ε = n := by omega
  have hw := weight_of_even hεn
  refine h.succ_of_reduced hE hA hε hεn fun G hG m j hj => ?_
  rw [show j = ρ by omega]
  obtain ⟨b, -, h1⟩ := h.isLevelZero hE hA hG
  have hs := exists_slope_ne_zero hE ha ρ
  set s₀ := Nat.find hs
  have hs₀ : w 0 (ρ + s₀) 0 ≠ 0 := Nat.find_spec hs
  have hs1 : ∀ s < s₀, w 0 (ρ + s) 0 = 0 := fun s hs' => not_not.1 (Nat.find_min hs hs')
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    refine h1.leadingMoment_eq_zero_of_shifted hE.expansion hN hε hw hρ s₀ m ?_
    set K := max (momentExponent (weight n) (m + s₀) ε 1) (ρ + s₀ + 1)
    have h2 := h.balance hC hO hR hmol hE hA hN hG (m + s₀) hε (by omega)
      (le_max_left _ (ρ + s₀ + 1))
    rw [Finset.sum_eq_single (ρ + s₀), Finset.sum_eq_single 0] at h2
    · rw [add_zero, add_zero, ite_eq_left rfl] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hs₀
      rw [h1.leadingMoment_succ hE.expansion hN (m + s₀) (ρ + s₀) ε 0] at h3
      exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 (by unfold momentExponent; omega))
    · intro d _ hd
      refine ite_eq_right ?_
      rw [hw]
      unfold weight
      split_ifs <;> omega
    · intro h3
      exact absurd (Finset.mem_range.2 (by omega)) h3
    · intro b _ hb
      refine Finset.sum_eq_zero fun d _ => ?_
      split_ifs with h3
      · obtain rfl : d = 0 := by
          rw [hw] at h3
          unfold weight at h3
          split_ifs at h3 <;> omega
        rw [add_zero, h1.leadingMoment_succ hE.expansion hN]
        rcases lt_or_ge b ρ with h4 | h4
        · rw [h1.leadingMoment_eq_zero hE.expansion hN (by omega), mul_zero, mul_zero]
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h4
          rcases lt_or_gt_of_ne (show s ≠ s₀ by omega) with h5 | h5
          · rw [hs1 s h5, zero_mul]
          · rw [h1.leadingMoment_eq_zero_of_shift hE.expansion hN hε hw hρ s (m + s₀)
              fun i hi => ih i (by omega), mul_zero, mul_zero]
      · rfl
    · intro h3
      exact absurd (Finset.mem_range.2 (by omega)) h3

/-- **Then the words are zero.** -/
theorem eq_zero (h : WordsVanishBelow mol 𝓕 r (weight 2) A)
    {a : Fin mol.numNuclei} (ha : 𝓕.ξ (mol.position a) ≠ 0) : A = 0 := by
  have h1 : ∀ n, WordsVanishBelow mol 𝓕 r (weight (2 + n)) A := fun n => by
    induction n with
    | zero => exact h
    | succ n ih => exact ih.raise hC hO hR hmol hE hA (Nat.le_add_right 2 n) ha
  obtain ⟨b, hb, hAb⟩ := hA
  refine hAb.eq_zero_of_moments (𝓕 := 𝓕) hE.expansion.pos fun i j k E => ?_
  obtain ⟨b', -, h2⟩ := (h1 E).isLevelZero hE ⟨b, hb, hAb⟩ .base
  refine h2.tendsto_of_lt hE.expansion (isWeight_weight _) i j k 1 ?_
  have : E ≤ weight (2 + E) k := by unfold weight; split_ifs <;> omega
  unfold momentExponent
  omega

end WordsVanishBelow

end MolecularGround
