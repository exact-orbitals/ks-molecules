module

public import MolecularGround.Analysis.SeriesSolution
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The series at the end of the path

The transform `H` at the end of the path has poles at the numbers `k/2 + 1`. Its polar parts are the
coefficients of a series, where `s^{k/2} (log s)ᵃ` belongs to `a! (z - k/2 - 1)^{-a-1}`. All linear
relations between a series and its derivative hold for the new series too, with `∂/∂s - β` in place
of `∂/∂s`.
-/

open Filter Topology Metric
open scoped Nat Real

@[expose] public noncomputable section

namespace MolecularGround

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

/-- The integral of `(z - k/2 - 1)ᵃ H(z)` around the point `k/2 + 1`. -/
def polarIntegral (H : ℂ → E) (k : ℤ) (a : ℕ) : E :=
  ∮ z in C((k : ℂ) / 2 + 1, 1 / 4), (z - (k / 2 + 1)) ^ a • H z

/-- The series of the polar parts of `H` at the points `k/2 + 1`. -/
def polarPart (H : ℂ → E) (k : ℤ) (a : ℕ) : E :=
  ((a ! : ℂ) * (2 * π * Complex.I))⁻¹ • polarIntegral H k a

/-- The numbers `z` with `2z ∉ ℤ`. -/
def offPoles : Set ℂ := {z | Complex.sin (2 * π * z) ≠ 0}

theorem mem_offPoles {z : ℂ} : z ∈ offPoles ↔ ∀ k : ℤ, z ≠ k / 2 + 1 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [offPoles, Set.mem_ofPred_eq, Ne, Complex.sin_eq_zero_iff, not_exists]
  refine ⟨fun h k hk => h (k + 2) ?_, fun h k hk => h (k - 2) ?_⟩
  · rw [hk]
    push_cast
    ring
  · have h1 : 2 * z = k := mul_right_cancel₀ hπ (by linear_combination hk)
    push_cast
    linear_combination h1 / 2

theorem add_half_mem_offPoles {z : ℂ} (hz : z ∈ offPoles) (n : ℤ) : z + n / 2 ∈ offPoles := by
  rw [mem_offPoles] at hz ⊢
  intro k hk
  refine hz (k - n) ?_
  push_cast
  linear_combination hk

theorem sphere_subset_offPoles (k : ℤ) : sphere ((k : ℂ) / 2 + 1) (1 / 4) ⊆ offPoles := by
  intro z hz
  rw [mem_offPoles]
  rintro n rfl
  rw [mem_sphere_iff_norm, add_sub_add_right_eq_sub, ← sub_div, ← Int.cast_sub, norm_div,
    Complex.norm_intCast, Complex.norm_ofNat] at hz
  have h1 : (2 * |((n - k : ℤ) : ℝ)|) = 1 := by linarith
  rw [← Int.cast_abs] at h1
  have h2 : 2 * |n - k| = 1 := by exact_mod_cast h1
  omega

theorem circleIntegrable_polar {H : ℂ → E} (hH : ContinuousOn H offPoles) (k : ℤ) (a : ℕ) :
    CircleIntegrable (fun z => (z - ((k : ℂ) / 2 + 1)) ^ a • H z) (k / 2 + 1) (1 / 4) :=
  ContinuousOn.circleIntegrable (by norm_num)
    ((by fun_prop : Continuous fun z : ℂ => (z - ((k : ℂ) / 2 + 1)) ^ a).continuousOn.smul
      (hH.mono (sphere_subset_offPoles k)))

theorem polarPart_congr {H H' : ℂ → E} (h : ∀ z ∈ offPoles, H z = H' z) :
    polarPart H = polarPart H' := by
  funext k a
  rw [polarPart, polarPart, polarIntegral, polarIntegral, circleIntegral.integral_congr
    (by norm_num) fun z hz => ?_]
  rw [h z (sphere_subset_offPoles k hz)]

theorem polarPart_map [CompleteSpace E] [CompleteSpace E'] {H : ℂ → E}
    (hH : ContinuousOn H offPoles) (T : E →L[ℂ] E') (k : ℤ) (a : ℕ) :
    polarPart (fun z => T (H z)) k a = T (polarPart H k a) := by
  rw [polarPart, polarPart, map_smul, polarIntegral, polarIntegral, circleIntegral, circleIntegral,
    ← T.intervalIntegral_comp_comm (circleIntegrable_polar hH k a).out]
  simp only [map_smul]

theorem polarPart_add {H H' : ℂ → E} (hH : ContinuousOn H offPoles)
    (hH' : ContinuousOn H' offPoles) : polarPart (H + H') = polarPart H + polarPart H' := by
  funext k a
  simp only [polarPart, polarIntegral, Pi.add_apply, smul_add]
  rw [circleIntegral.integral_add (circleIntegrable_polar hH k a) (circleIntegrable_polar hH' k a),
    smul_add]

theorem circleIntegral_add_right (f : ℂ → E) (c w : ℂ) (r : ℝ) :
    (∮ z in C(c, r), f (z + w)) = ∮ z in C(c + w, r), f z := by
  simp only [circleIntegral, deriv_circleMap, circleMap]
  congr! 4
  ring

theorem polarPart_shift (H : ℂ → E) (n k : ℤ) (a : ℕ) :
    polarPart (fun z => H (z - n / 2)) k a = polarPart H (k - n) a := by
  have h := circleIntegral_add_right (fun z => (z - (((k - n : ℤ) : ℂ) / 2 + 1)) ^ a • H z)
    (k / 2 + 1) (-n / 2) (1 / 4)
  rw [polarPart, polarPart, polarIntegral, polarIntegral]
  congr 1
  rw [show ((k - n : ℤ) : ℂ) / 2 + 1 = k / 2 + 1 + -n / 2 by push_cast; ring] at h ⊢
  rw [← h]
  refine circleIntegral.integral_congr (by norm_num) fun z _ => ?_
  congr 2
  all_goals ring

theorem polarPart_orderDeriv {H : ℂ → E} (hH : ContinuousOn H offPoles) (β : ℂ) :
    polarPart (orderDeriv β H) = seriesDeriv β (polarPart H) := by
  funext k a
  have h1 : ∀ m : ℕ, polarIntegral H (k + 2) m =
      ∮ z in C((k : ℂ) / 2 + 1, 1 / 4), (z - (k / 2 + 1)) ^ m • H (z + 1) := fun m => by
    have h := circleIntegral_add_right (fun z => (z - (((k + 2 : ℤ) : ℂ) / 2 + 1)) ^ m • H z)
      (k / 2 + 1) 1 (1 / 4)
    have hc : ((k + 2 : ℤ) : ℂ) / 2 + 1 = k / 2 + 1 + 1 := by push_cast; ring
    rw [hc] at h
    rw [polarIntegral, hc, ← h]
    simp only [add_sub_add_right_eq_sub]
  have hH1 : ContinuousOn (fun z => H (z + 1)) offPoles := hH.comp (by fun_prop) fun z hz => by
    simpa using add_half_mem_offPoles hz 2
  have h2 := fun m => circleIntegrable_polar hH1 k m
  have h5 : CircleIntegrable (fun z => ((k : ℂ) / 2 + 1) • (z - ((k : ℂ) / 2 + 1)) ^ a • H (z + 1))
      (k / 2 + 1) (1 / 4) := (h2 a).const_smul
  have h6 : CircleIntegrable (fun z => β • (z - ((k : ℂ) / 2 + 1)) ^ a • H z)
      (k / 2 + 1) (1 / 4) := (circleIntegrable_polar hH k a).const_smul
  have h7 : CircleIntegrable (fun z => (z - ((k : ℂ) / 2 + 1)) ^ (a + 1) • H (z + 1) +
      ((k : ℂ) / 2 + 1) • (z - ((k : ℂ) / 2 + 1)) ^ a • H (z + 1)) (k / 2 + 1) (1 / 4) :=
    (h2 (a + 1)).add h5
  have h3 : polarIntegral (orderDeriv β H) k a = polarIntegral H (k + 2) (a + 1) +
      ((k : ℂ) / 2 + 1) • polarIntegral H (k + 2) a - β • polarIntegral H k a := by
    rw [h1, h1, polarIntegral, polarIntegral, ← circleIntegral.integral_smul,
      ← circleIntegral.integral_smul, ← circleIntegral.integral_add (h2 _) h5,
      ← circleIntegral.integral_sub h7 h6]
    refine circleIntegral.integral_congr (by norm_num) fun z _ => ?_
    rw [orderDeriv]
    module
  have h4 : ((a : ℂ) + 1) * (((a + 1)! : ℕ) * (2 * π * Complex.I))⁻¹ =
      ((a ! : ℂ) * (2 * π * Complex.I))⁻¹ := by
    have : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast a.succ_ne_zero
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [seriesDeriv, polarPart, polarPart, polarPart, polarPart, h3, smul_smul ((a : ℂ) + 1), h4]
  module

/-- An entire function has no polar parts. -/
theorem polarPart_of_differentiableOn {H : ℂ → E} {k : ℤ} (a : ℕ)
    (hH : DifferentiableOn ℂ H (closedBall ((k : ℂ) / 2 + 1) (1 / 4))) : polarPart H k a = 0 := by
  rw [polarPart, polarIntegral, DiffContOnCl.circleIntegral_eq_zero (by norm_num), smul_zero]
  refine ((by fun_prop : Differentiable ℂ fun z : ℂ =>
    (z - ((k : ℂ) / 2 + 1)) ^ a).differentiableOn.smul hH).diffContOnCl_ball subset_rfl

/-- A pole of order `N` has at most `N` polar parts. -/
theorem polarPart_of_le {H B : ℂ → E} {N : ℕ} (hB : Differentiable ℂ B)
    (h : ∀ z ∈ offPoles, Complex.sin (2 * π * z) ^ N • H z = B z) (k : ℤ) {a : ℕ} (ha : N ≤ a) :
    polarPart H k a = 0 := by
  set c : ℂ := (k : ℂ) / 2 + 1 with hc
  let s : ℂ → ℂ := fun z => Complex.sin (2 * π * z)
  have hsd : Differentiable ℂ s := by fun_prop
  have hsc : s c = 0 := by
    simp only [s, hc]
    rw [Complex.sin_eq_zero_iff]
    exact ⟨k + 2, by push_cast; ring⟩
  have hτ : Differentiable ℂ (dslope s c) := fun z =>
    ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).2
      hsd.differentiableOn).differentiableAt Filter.univ_mem
  have hsτ : ∀ z, s z = (z - c) * dslope s c z := fun z => by
    rw [← smul_eq_mul, sub_smul_dslope, hsc, sub_zero]
  have hτ0 : ∀ z ∈ closedBall c (1 / 4), dslope s c z ≠ 0 := fun z hz h0 => by
    by_cases hzc : z = c
    · have h1 : HasDerivAt s (Complex.cos (2 * π * c) * (2 * π)) c := by
        simpa using ((hasDerivAt_id c).const_mul (2 * π : ℂ)).csin
      have h2 : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      rw [hzc, dslope_same, h1.deriv, mul_eq_zero, or_iff_left h2] at h0
      have h3 := Complex.sin_sq_add_cos_sq (2 * π * c)
      rw [h0, show Complex.sin (2 * π * c) = 0 from hsc] at h3
      norm_num at h3
    · refine (mem_offPoles (z := z)).2 (fun n hn => ?_) ((hsτ z).trans (by rw [h0, mul_zero]))
      rw [mem_closedBall_iff_norm, hn, hc, add_sub_add_right_eq_sub, ← sub_div, ← Int.cast_sub,
        norm_div, Complex.norm_intCast, Complex.norm_ofNat, ← Int.cast_abs] at hz
      have h1 : ((|n - k| : ℤ) : ℝ) < 1 := by linarith
      have h2 : |n - k| < 1 := by exact_mod_cast h1
      exact hzc (by rw [hn, hc, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)])
  rw [polarPart, polarIntegral, circleIntegral.integral_congr (by norm_num)
    (g := fun z => (z - c) ^ (a - N) • (dslope s c z ^ N)⁻¹ • B z) fun z hz => ?_,
    DiffContOnCl.circleIntegral_eq_zero (by norm_num), smul_zero]
  · refine DifferentiableOn.diffContOnCl_ball (U := closedBall c (1 / 4)) ?_ subset_rfl
    exact (by fun_prop : Differentiable ℂ fun z => (z - c) ^ (a - N)).differentiableOn.smul
      (((hτ.pow N).differentiableOn.inv fun z hz => pow_ne_zero _ (hτ0 z hz)).smul
        hB.differentiableOn)
  · have hz' := sphere_subset_offPoles k hz
    have hzc : z - c ≠ 0 := fun h0 => hz' (by
      rw [← hsc, sub_eq_zero.1 h0])
    beta_reduce
    rw [← h z hz', show Complex.sin (2 * π * z) = s z from rfl, hsτ, smul_smul, smul_smul]
    congr 1
    have := hτ0 z (sphere_subset_closedBall hz)
    rw [mul_pow, mul_comm ((z - c) ^ N), mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ this),
      ← pow_add, Nat.sub_add_cancel ha]

namespace HasTransform

variable {p : JumpPath} {F S : ℤ → ℕ → E} {H HS : ℂ → E}

theorem continuousOn (hF : HasTransform p F H) : ContinuousOn H offPoles := by
  obtain ⟨h, B, A, N, c, hF⟩ := hF
  have h1 : ContinuousOn (fun z : ℂ => (Complex.sin (2 * π * z) ^ N)⁻¹ • B z) offPoles :=
    (ContinuousOn.inv₀ (by fun_prop) fun z hz => pow_ne_zero _ hz).smul
      hF.differentiable_num.continuous.continuousOn
  refine h1.congr fun z hz => ?_
  beta_reduce
  rw [← hF.eq_num z (Or.inr hz), inv_smul_smul₀ (pow_ne_zero _ hz)]

variable [CompleteSpace E]

/-- The new series ends in both directions as it should. -/
theorem exists_polarPart_eq_zero (hF : HasTransform p F H) :
    ∃ n : ℕ, ∀ (k : ℤ) (a : ℕ), (n : ℤ) < k ∨ n < a → polarPart H k a = 0 := by
  obtain ⟨h, B, A, N, c, hF⟩ := hF
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * c)
  refine ⟨max N m, fun k a hka => hka.elim (fun hk => ?_) fun ha =>
    polarPart_of_le hF.differentiable_num (fun z hz => hF.eq_num z (Or.inr hz)) k
      ((le_max_left N m).trans ha.le)⟩
  obtain ⟨hd, hsum⟩ := hF.hasLastGrowth.hasSum_last (hF.differentiable _ le_rfl)
  refine polarPart_of_differentiableOn a ((hd.mono fun z hz => ?_).congr fun z hz => ?_)
  all_goals
    have h1 : c < z.re := by
      have h2 := (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hz)
      have h3 : ((k : ℂ) / 2 + 1).re = (k : ℝ) / 2 + 1 := by simp
      rw [Complex.sub_re, h3] at h2
      have h4 : (m : ℝ) < k := by exact_mod_cast (Int.ofNat_le.2 (le_max_right N m)).trans_lt hk
      linarith [neg_abs_le (z.re - ((k : ℝ) / 2 + 1))]
  · exact h1
  · exact (hF.last z h1).unique (hsum z h1)

/-- **Linear relations.** A relation between a series, its derivative and a second series holds for
the transforms, and for the series of the polar parts. -/
theorem relation [CompleteSpace E'] (hF : HasTransform p F H) (hS : HasTransform p S HS)
    (T T' : E →L[ℂ] E') (h : ∀ k a, T (F k a) + T' (seriesDeriv 0 F k a + S k a) = 0) :
    (∀ z ∈ offPoles, T (H z) + T' (orderDeriv p.endpoint H z + HS z) = 0) ∧
      ∀ k a, T (polarPart H k a) +
        T' (seriesDeriv p.endpoint (polarPart H) k a + polarPart HS k a) = 0 := by
  have h1 := (hF.map T).add ((hF.deriv.add hS).map T')
  have h2 : ∀ z ∈ offPoles, T (H z) + T' (orderDeriv p.endpoint H z + HS z) = 0 := fun z hz =>
    HasTransform.eq_zero (by
      convert h1 using 1
      exact (funext₂ h).symm) hz
  refine ⟨h2, fun k a => ?_⟩
  have h3 : polarPart ((fun z => T (H z)) + fun z => T' ((orderDeriv p.endpoint H + HS) z)) k a =
      0 := by
    refine (congrFun₂ (polarPart_congr (H' := 0) h2) k a).trans ?_
    exact polarPart_of_differentiableOn a (differentiableOn_const 0)
  rwa [polarPart_add (hF.map T).continuousOn ((hF.deriv.add hS).map T').continuousOn,
    Pi.add_apply, Pi.add_apply, polarPart_map hF.continuousOn,
    polarPart_map (hF.deriv.add hS).continuousOn,
    polarPart_add hF.deriv.continuousOn hS.continuousOn, polarPart_orderDeriv hF.continuousOn] at h3

end HasTransform

/-- The first polar part at `z = 1` of a function `-(z-1)⁻¹ H(z-1)`. -/
theorem polarPart_zero_zero [CompleteSpace E] {H H' : ℂ → E} (hH : Differentiable ℂ H)
    (h : ∀ z ∈ offPoles, (z - 1) • H' z = -H (z - 1)) : polarPart H' 0 0 = -H 0 := by
  have h1 := DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (c := 1) (w := 1)
    (R := 1 / 4) (f := fun z => -H (z - 1)) (Differentiable.diffContOnCl (by fun_prop)) (by simp)
  rw [sub_self] at h1
  rw [← h1, polarPart, polarIntegral]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, one_smul, Int.cast_zero, zero_div,
    zero_add]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
  have h2 : z ∈ offPoles := sphere_subset_offPoles 0 (by simpa using hz)
  have h3 : z - 1 ≠ 0 := fun h0 => mem_offPoles.1 h2 0 (by simpa [sub_eq_zero] using h0)
  rw [← h z h2, inv_smul_smul₀ h3]

/-- A series with values in the kernel of `∂/∂s + h - b` is constant in `s`. -/
theorem eq_zero_of_solves {ι : Type*} {ξ χ : ι → E →L[ℂ] ℂ} {b : ℂ} {P R : E →L[ℂ] E}
    {G : ℤ → ℕ → E} {n : ℕ} (hR : IsReducedInverse ξ χ b P R)
    (hG : ∀ (k : ℤ) (a : ℕ), (n : ℤ) < k ∨ n < a → G k a = 0)
    (h : ∀ k a, Solves ξ χ b (G k a) (-seriesDeriv 0 G k a)) :
    G 0 0 = P (G 0 0) ∧ ∀ k a, k ≠ 0 ∨ a ≠ 0 → G k a = 0 := by
  have h1 : ∀ k, (∀ a, k + 2 ≠ 0 ∨ a ≠ 0 → G (k + 2) a = 0) → ∀ a, seriesDeriv 0 G k a = 0 := by
    intro k hk a
    rw [seriesDeriv, hk (a + 1) (Or.inr a.succ_ne_zero)]
    by_cases h2 : k + 2 = 0
    · obtain rfl : k = -2 := by omega
      norm_num
    · simp [hk a (Or.inl h2)]
  have h2 : ∀ k, (∀ a, k + 2 ≠ 0 ∨ a ≠ 0 → G (k + 2) a = 0) → ∀ a, G k a = P (G k a) :=
    fun k hk a => by
      have h3 := hR.eq_add _ _ (h k a)
      rwa [h1 k hk a, neg_zero, map_zero, add_zero] at h3
  have h3 : ∀ m : ℕ, ∀ k : ℤ, (n : ℤ) - m < k → ∀ a, k ≠ 0 ∨ a ≠ 0 → G k a = 0 := by
    intro m
    induction m with
    | zero => exact fun k hk a _ => hG k a (Or.inl (by simpa using hk))
    | succ m ih =>
      intro k hk
      have h4 := h2 k (ih (k + 2) (by push_cast at hk; omega))
      have h5 : ∀ a : ℕ, ((k : ℂ) / 2) • G k a + ((a : ℂ) + 1) • G k (a + 1) = 0 := fun a => by
        have h6 := hR.eq_zero _ _ (h (k - 2) a)
        rw [seriesDeriv, sub_add_cancel] at h6
        simp only [map_neg, map_add, map_smul, zero_smul, sub_zero, neg_eq_zero, ← h4]
          at h6
        rw [← h6]
        congr 2
        push_cast
        ring
      by_cases hk0 : k = 0
      · intro a ha
        obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ha.resolve_left (not_not.2 hk0))
        have h6 := h5 a
        rw [hk0, Int.cast_zero, zero_div, zero_smul, zero_add] at h6
        rw [hk0]
        exact (smul_eq_zero.1 h6).resolve_left (by exact_mod_cast a.succ_ne_zero)
      · have h6 : ∀ i a : ℕ, n < a + i → G k a = 0 := fun i => by
          induction i with
          | zero => exact fun a ha => hG k a (Or.inr ha)
          | succ i ih =>
            intro a ha
            have h7 := h5 a
            rw [ih (a + 1) (by omega), smul_zero, add_zero] at h7
            exact (smul_eq_zero.1 h7).resolve_left
              (div_ne_zero (Int.cast_ne_zero.2 hk0) two_ne_zero)
        exact fun a _ => h6 (n + 1) a (by omega)
  have h4 : ∀ k a, k ≠ 0 ∨ a ≠ 0 → G k a = 0 := fun k =>
    h3 ((n : ℤ) - k + 1).toNat k (by omega)
  exact ⟨h2 0 (h4 _) 0, h4⟩

end MolecularGround
