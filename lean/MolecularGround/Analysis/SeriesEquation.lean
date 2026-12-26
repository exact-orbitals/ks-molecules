module

public import MolecularGround.Analysis.SeriesTransform
import Mathlib.Tactic.Abel

/-!
# The first equation for series

Let `P` be a projection and `S` a linear map with `P S = S P = 0`. For series
`f = ∑ s^{k/2} (log s)ᵃ f_{k,a}` with bounded `k` the equation
`f - P f + (P + S) ∂f/∂s = g` has a solution for every `g`, and the solution is unique up to a
constant in the range of `P`.
-/

@[expose] public noncomputable section

namespace MolecularGround

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {P S : E →ₗ[ℂ] E} {f g : ℤ → ℕ → E}

/-- The operator `f - P f + (P + S) ∂f/∂s` on series. -/
def firstOperator (P S : E →ₗ[ℂ] E) (f : ℤ → ℕ → E) (k : ℤ) (a : ℕ) : E :=
  f k a - P (f k a) + (P (seriesDeriv 0 f k a) + S (seriesDeriv 0 f k a))

theorem seriesDeriv_zero_apply (f : ℤ → ℕ → E) (k : ℤ) (a : ℕ) :
    seriesDeriv 0 f k a = ((k : ℂ) / 2 + 1) • f (k + 2) a + ((a : ℂ) + 1) • f (k + 2) (a + 1) := by
  rw [seriesDeriv, zero_smul, sub_zero]

/-- **Uniqueness.** A solution of the homogeneous equation is a constant in the range of `P`. -/
theorem eq_of_firstOperator_eq_zero (hPP : ∀ x, P (P x) = P x) (hSP : ∀ x, S (P x) = 0)
    (hPS : ∀ x, P (S x) = 0) {N : ℤ} (hN : ∀ k > N, ∀ a, f k a = 0)
    (hA : ∀ k, ∃ A : ℕ, ∀ a ≥ A, f k a = 0) (h : ∀ k a, firstOperator P S f k a = 0) (k : ℤ)
    (a : ℕ) : f k a = if k = 0 ∧ a = 0 then P (f 0 0) else 0 := by
  have h1 : ∀ k a, P (seriesDeriv 0 f k a) = 0 := fun k a => by
    have := congrArg P (h k a)
    simpa [firstOperator, hPP, hPS] using this
  -- the part in the range of `P` is constant
  have h2 : ∀ k a, k ≠ 0 ∨ a ≠ 0 → P (f k a) = 0 := fun k a hka => by
    have h3 : ∀ a, ((k : ℂ) / 2) • P (f k a) + ((a : ℂ) + 1) • P (f k (a + 1)) = 0 := fun a => by
      have h4 := h1 (k - 2) a
      rw [seriesDeriv_zero_apply, map_add, map_smul, map_smul, sub_add_cancel] at h4
      rw [← h4]
      congr 2
      push_cast
      ring
    by_cases hk : k = 0
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hka.resolve_left (not_not.2 hk))
      have h4 := h3 a
      rw [hk, Int.cast_zero, zero_div, zero_smul, zero_add] at h4
      rw [hk]
      exact (smul_eq_zero.1 h4).resolve_left (Nat.cast_add_one_ne_zero a)
    · obtain ⟨A, hA⟩ := hA k
      by_contra ha
      have h5 : ∀ m, P (f k (a + m)) ≠ 0 := fun m => by
        induction m with
        | zero => exact ha
        | succ m ih =>
          intro h6
          have h4 := h3 (a + m)
          rw [show a + m + 1 = a + (m + 1) from rfl, h6, smul_zero, add_zero] at h4
          exact ih ((smul_eq_zero.1 h4).resolve_left
            (div_ne_zero (Int.cast_ne_zero.2 hk) two_ne_zero))
      exact h5 A (by rw [hA _ (Nat.le_add_left _ _), map_zero])
  have h3 : ∀ m : ℕ, ∀ k > N - m, ∀ a, f k a = P (f k a) := fun m => by
    induction m with
    | zero => exact fun k hk a => by rw [hN k (by simpa using hk) a, map_zero]
    | succ m ih =>
      intro k hk a
      have h4 := h k a
      have h5 : ∀ a, S (f (k + 2) a) = 0 := fun a => by
        rw [ih (k + 2) (by push_cast at hk ⊢; omega) a, hSP]
      have h6 : S (seriesDeriv 0 f k a) = 0 := by
        rw [seriesDeriv_zero_apply, map_add, map_smul, map_smul, h5, h5, smul_zero, smul_zero,
          add_zero]
      rw [firstOperator, h1, h6, add_zero, add_zero] at h4
      exact sub_eq_zero.1 h4
  have h4 := h3 (N - k + 1).toNat k (by omega) a
  split_ifs with h5
  · rw [h5.1, h5.2] at h4 ⊢
    exact h4
  · rw [h4, h2 k a (by tauto)]

/-- A primitive with respect to the logarithm. -/
theorem exists_log_primitive (c : ℂ) (v : E) (A : ℕ) : ∀ q : ℕ → E, (∀ a ≥ A, q a = 0) →
    ∃ p : ℕ → E, (∀ a, c • p a + ((a : ℂ) + 1) • p (a + 1) = q a) ∧ (c = 0 → p 0 = v) ∧
      (∀ a ≥ A + 1, p a = 0) ∧
      ∀ E₀ : Submodule ℂ E, v ∈ E₀ → (∀ a, q a ∈ E₀) → ∀ a, p a ∈ E₀ := by
  by_cases hc : c = 0
  · refine fun q hq => ⟨fun a => a.casesOn v fun a => ((a : ℂ) + 1)⁻¹ • q a, fun a => ?_,
      fun _ => rfl, fun a ha => ?_, fun E₀ hv h a => ?_⟩
    · simp only [hc, zero_smul, zero_add]
      rw [smul_inv_smul₀ (Nat.cast_add_one_ne_zero a)]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      simp [hq a (by omega)]
    · cases a with
      | zero => exact hv
      | succ a => exact E₀.smul_mem _ (h a)
  · suffices ∀ q : ℕ → E, (∀ a ≥ A, q a = 0) → ∃ p : ℕ → E,
        (∀ a, c • p a + ((a : ℂ) + 1) • p (a + 1) = q a) ∧ (∀ a ≥ A, p a = 0) ∧
        ∀ E₀ : Submodule ℂ E, (∀ a, q a ∈ E₀) → ∀ a, p a ∈ E₀ by
      intro q hq
      obtain ⟨p, h1, h2, h3⟩ := this q hq
      exact ⟨p, h1, fun h => absurd h hc, fun a ha => h2 a (by omega), fun E₀ _ => h3 E₀⟩
    induction A with
    | zero =>
      exact fun q hq => ⟨0, fun a => by simp [hq a (Nat.zero_le a)], fun _ _ => rfl,
        fun E₀ _ _ => E₀.zero_mem⟩
    | succ A ih =>
      intro q hq
      let t : ℕ → E := Pi.single A (c⁻¹ • q A)
      obtain ⟨p, h1, h2, h3⟩ := ih (fun a => q a - (c • t a + ((a : ℂ) + 1) • t (a + 1)))
        fun a ha => by
          rcases eq_or_lt_of_le ha with rfl | ha
          · simp [t, smul_inv_smul₀ hc]
          · simp [t, hq a (by omega), Pi.single_eq_of_ne (by omega : a ≠ A),
              Pi.single_eq_of_ne (by omega : a + 1 ≠ A)]
      refine ⟨fun a => p a + t a, fun a => ?_, fun a ha => ?_, fun E₀ h a => ?_⟩
      · have h4 := h1 a
        rw [eq_sub_iff_add_eq] at h4
        rw [← h4]
        module
      · simp [t, h2 a (by omega), Pi.single_eq_of_ne (by omega : a ≠ A)]
      · have ht : ∀ a, t a ∈ E₀ := fun a => by
          by_cases ha : a = A
          · rw [ha]
            simpa [t] using E₀.smul_mem _ (h A)
          · simp [t, Pi.single_eq_of_ne ha]
        exact E₀.add_mem (h3 E₀ (fun a => E₀.sub_mem (h a) (E₀.add_mem (E₀.smul_mem _ (ht a))
          (E₀.smul_mem _ (ht _)))) a) (ht a)

/-- **Existence.** The constant `v` in the range of `P` is free. If the series `g` ends at `N`, the
solution ends at `N + 2`. -/
theorem exists_firstOperator_eq (hPP : ∀ x, P (P x) = P x) (hSP : ∀ x, S (P x) = 0)
    (hPS : ∀ x, P (S x) = 0) {N : ℤ} (hN : ∀ k > N, ∀ a, g k a = 0) {A : ℕ}
    (hA : ∀ k, ∀ a ≥ A, g k a = 0) {v : E} (hv : P v = v) (hvN : v = 0 ∨ -2 ≤ N) :
    ∃ f : ℤ → ℕ → E, (∀ k a, firstOperator P S f k a = g k a) ∧ P (f 0 0) = v ∧
      (∀ k > N + 2, ∀ a, f k a = 0) ∧ (∀ k, ∀ a ≥ A + 1, f k a = 0) ∧
      ∀ E₀ : Submodule ℂ E, (∀ x ∈ E₀, P x ∈ E₀) → (∀ x ∈ E₀, S x ∈ E₀) → v ∈ E₀ →
        (∀ k a, g k a ∈ E₀) → ∀ k a, f k a ∈ E₀ := by
  -- the part in the range of `P`
  choose φ hφ hφv hφA hφE using fun k : ℤ => exists_log_primitive ((k : ℂ) / 2)
    (if k = 0 then v else 0) A (fun a => P (g (k - 2) a)) fun a ha => by rw [hA _ a ha, map_zero]
  have hP0 : ∀ k a, P (φ k a) = φ k a := fun k a => by
    have h := hφE k (LinearMap.range P) (by
      split_ifs
      · exact ⟨v, hv⟩
      · exact Submodule.zero_mem _) (fun a => ⟨_, rfl⟩) a
    obtain ⟨x, hx⟩ := h
    rw [← hx, hPP]
  have hφd : ∀ k a, seriesDeriv 0 φ k a = P (g k a) := fun k a => by
    have h := hφ (k + 2) a
    rw [add_sub_cancel_right] at h
    rw [seriesDeriv_zero_apply, ← h]
    congr 2
    push_cast
    ring
  -- the part in the kernel of `P`
  let Q : (m : ℕ) → ((b : ℕ) → b < m → ℕ → E) → ℕ → E := fun m w a =>
    g (N - m) a - P (g (N - m) a) - if h : 2 ≤ m then
      S ((((N - m : ℤ) : ℂ) / 2 + 1) • w (m - 2) (by omega) a +
        ((a : ℂ) + 1) • w (m - 2) (by omega) (a + 1)) else 0
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ → E, ∀ m, w m = Q m fun b _ => w b :=
    ⟨wellFounded_lt.fix Q, fun m => wellFounded_lt.fix_eq Q m⟩
  let ω : ℤ → ℕ → E := fun k a => if k ≤ N then w (N - k).toNat a else 0
  have hωN : ∀ k > N, ∀ a, ω k a = 0 := fun k hk a => ite_eq_right (not_le.2 hk)
  have hω : ∀ k a, ω k a = g k a - P (g k a) - S (seriesDeriv 0 ω k a) := fun k a => by
    by_cases hk : k ≤ N
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = N - m := ⟨(N - k).toNat, by omega⟩
      have h1 : ω (N - m) a = w m a := by simp [ω]
      rw [h1, hw, seriesDeriv_zero_apply]
      simp only [Q]
      congr 1
      split_ifs with h
      · have h2 : ∀ a, ω (N - m + 2) a = w (m - 2) a := fun a => by
          have h3 : (N - (N - m + 2)).toNat = m - 2 := by omega
          simp only [ω, h3]
          exact ite_eq_left (by omega)
        rw [h2, h2]
      · rw [hωN _ (by omega), hωN _ (by omega), smul_zero, smul_zero, add_zero, map_zero]
    · rw [not_le] at hk
      rw [seriesDeriv_zero_apply, hωN k hk, hωN _ (by omega), hωN _ (by omega), hN k hk]
      simp
  have hωind : ∀ p : (ℕ → E) → Prop, p 0 → (∀ k, p (ω (k + 2)) → p (ω k)) → ∀ k, p (ω k) :=
    fun p h0 h k => by
      have h1 : ∀ m : ℕ, ∀ k > N - m, p (ω k) := fun m => by
        induction m with
        | zero =>
          intro k hk
          rw [show ω k = 0 from funext (hωN k (by simpa using hk))]
          exact h0
        | succ m ih => exact fun k hk => h k (ih (k + 2) (by push_cast at hk ⊢; omega))
      exact h1 (N - k + 1).toNat k (by omega)
  have hPω : ∀ k a, P (ω k a) = 0 := fun k a => by
    rw [hω, map_sub, map_sub, hPP, sub_self, hPS, sub_self]
  have hSφ : ∀ k a, S (φ k a) = 0 := fun k a => by rw [← hP0, hSP]
  refine ⟨fun k a => φ k a + ω k a, fun k a => ?_, ?_, fun k hk a => ?_, fun k a ha => ?_,
    fun E₀ hE hE' hv' hg k a => ?_⟩
  · have h1 : seriesDeriv 0 (fun k a => φ k a + ω k a) k a =
        seriesDeriv 0 φ k a + seriesDeriv 0 ω k a := by
      simp only [seriesDeriv_zero_apply]
      module
    have h2 : P (seriesDeriv 0 ω k a) = 0 := by
      rw [seriesDeriv_zero_apply, map_add, map_smul, map_smul, hPω, hPω, smul_zero, smul_zero,
        add_zero]
    rw [firstOperator, h1, map_add, map_add, map_add, hP0, hPω, h2, hφd, hPP, hSP]
    rw [hω k a]
    abel
  · rw [map_add, hP0, hPω, add_zero, hφv 0 (by simp), ite_eq_left rfl]
  · beta_reduce
    rw [hωN k (by omega), add_zero]
    have h := hφE k ⊥ (by
      split_ifs with h
      · exact (Submodule.mem_bot _).2 (hvN.resolve_right (by omega))
      · exact Submodule.zero_mem _) (fun a => by
        rw [hN _ (by omega), map_zero]
        exact Submodule.zero_mem _) a
    exact (Submodule.mem_bot _).1 h
  · beta_reduce
    rw [hφA k a ha, zero_add]
    refine hωind (fun f => ∀ a ≥ A, f a = 0) (fun _ _ => rfl) (fun k ih a ha => ?_) k a (by omega)
    rw [hω, hA k a ha, seriesDeriv_zero_apply, ih a ha, ih (a + 1) (by omega)]
    simp
  · refine E₀.add_mem (hφE k E₀ (by split_ifs; exacts [hv', E₀.zero_mem])
      (fun a => hE _ (hg _ a)) a) ?_
    refine hωind (fun f => ∀ a, f a ∈ E₀) (fun _ => E₀.zero_mem) (fun k ih a => ?_) k a
    rw [hω, seriesDeriv_zero_apply]
    exact E₀.sub_mem (E₀.sub_mem (hg k a) (hE _ (hg k a)))
      (hE' _ (E₀.add_mem (E₀.smul_mem _ (ih a)) (E₀.smul_mem _ (ih _))))

end MolecularGround
