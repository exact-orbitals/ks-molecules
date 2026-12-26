module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Basic.Complex.Basic

/-!
# Series with logarithms

A Laurent series in `σ` with coefficients in `ℂ[ℓ]` stands for a series in powers of `σ` and in the
logarithm `ℓ`. The derivations of such series have the form
`∑ fₖ σᵏ ↦ ∑ (α k fₖ + ∂fₖ/∂ℓ) σ^{k+e}`. This file finds primitives.
-/

open HahnSeries LaurentSeries Polynomial

@[expose] public noncomputable section

namespace MolecularGround

variable {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The map `∑ fₖ σᵏ ↦ ∑ (α k fₖ + δ fₖ) σᵏ` of Laurent series. -/
def eulerMap (δ : Derivation ℂ S S) (α : ℂ) : S⸨X⸩ →ₗ[ℂ] S⸨X⸩ where
  toFun f := ⟨fun k => (α * k) • f.coeff k + δ (f.coeff k),
    f.isPWO_support.mono fun k hk hf => hk (by simp [show f.coeff k = 0 from hf])⟩
  map_add' f g := by
    ext k
    simp only [HahnSeries.coeff_add, smul_add, map_add]
    abel
  map_smul' c f := by
    ext k
    simp only [HahnSeries.coeff_smul, Derivation.map_smul, RingHom.id_apply, smul_add, smul_comm c]

theorem coeff_eulerMap (δ : Derivation ℂ S S) (α : ℂ) (f : S⸨X⸩) (k : ℤ) :
    (eulerMap δ α f).coeff k = (α * k) • f.coeff k + δ (f.coeff k) := rfl

theorem eulerMap_mul (δ : Derivation ℂ S S) (α : ℂ) (f g : S⸨X⸩) :
    eulerMap δ α (f * g) = f * eulerMap δ α g + g * eulerMap δ α f := by
  have h : ∀ f : S⸨X⸩, (eulerMap δ α f).support ⊆ f.support := fun f k hk hf => hk (by
    simp [coeff_eulerMap, show f.coeff k = 0 from hf])
  ext k
  rw [mul_comm g, HahnSeries.coeff_add, coeff_mul_right' g.isPWO_support (h g),
    coeff_mul_left' f.isPWO_support (h f), ← Finset.sum_add_distrib]
  simp only [coeff_eulerMap, HahnSeries.coeff_mul, Finset.smul_sum, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← (Finset.mem_antidiagonal.1 hx).2.2, Derivation.leibniz]
  push_cast
  simp only [smul_eq_mul, Algebra.smul_def, map_mul, map_add]
  ring

/-- The derivation `∑ fₖ σᵏ ↦ ∑ (α k fₖ + δ fₖ) σ^{k+e}` of Laurent series. -/
def shiftDeriv (δ : Derivation ℂ S S) (α : ℂ) (e : ℤ) : S⸨X⸩ →ₗ[ℂ] S⸨X⸩ where
  toFun f := single e 1 * eulerMap δ α f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by
    ext k
    obtain ⟨m, rfl⟩ : ∃ m, k = m + e := ⟨k - e, by ring⟩
    simp only [map_smul, coeff_single_mul_add, HahnSeries.coeff_smul, one_mul, RingHom.id_apply]

theorem shiftDeriv_mul (δ : Derivation ℂ S S) (α : ℂ) (e : ℤ) (f g : S⸨X⸩) :
    shiftDeriv δ α e (f * g) = shiftDeriv δ α e f * g + f * shiftDeriv δ α e g := by
  simp only [shiftDeriv, LinearMap.coe_mk, AddHom.coe_mk, eulerMap_mul]
  ring

theorem coeff_shiftDeriv (δ : Derivation ℂ S S) (α : ℂ) (e : ℤ) (f : S⸨X⸩) (k : ℤ) :
    (shiftDeriv δ α e f).coeff (k + e) = (α * k) • f.coeff k + δ (f.coeff k) :=
  coeff_single_mul_add.trans (one_mul _)

/-! ### Primitives -/

/-- `(c + d/dℓ) p = q` has a solution, and for `c = 0` its value at `0` is free. -/
theorem exists_polynomial_primitive (c : ℂ) (q : ℂ[X]) (v : ℂ) :
    ∃ p : ℂ[X], c • p + derivative p = q ∧ (c = 0 → p.coeff 0 = v) := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨C v + ∑ n ∈ q.support, C (q.coeff n / (n + 1)) * X ^ (n + 1), ?_, fun _ => ?_⟩
    · rw [zero_smul, zero_add, derivative_add, derivative_C, zero_add, derivative_sum]
      conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
      congr 2
      push_cast
      field_simp
    · simp
  · refine ⟨∑ m ∈ Finset.range (q.natDegree + 1), ((-1) ^ m * (c ^ (m + 1))⁻¹) •
      (⇑Polynomial.derivative)^[m] q, ?_, fun h => absurd h hc⟩
    have h1 : ∀ m : ℕ, c • (((-1) ^ m * (c ^ (m + 1))⁻¹) • (⇑Polynomial.derivative)^[m] q) +
        Polynomial.derivative (((-1) ^ m * (c ^ (m + 1))⁻¹) • (⇑Polynomial.derivative)^[m] q) =
        ((-1) ^ m * (c ^ m)⁻¹) • (⇑Polynomial.derivative)^[m] q -
          ((-1) ^ (m + 1) * (c ^ (m + 1))⁻¹) • (⇑Polynomial.derivative)^[m + 1] q := fun m => by
      rw [Polynomial.derivative_smul, ← Function.iterate_succ_apply' (f := ⇑Polynomial.derivative),
        smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2 <;> field_simp <;> ring
    rw [derivative_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_range_sub',
      iterate_derivative_eq_zero (Nat.lt_succ_self _)]
    simp

theorem eq_zero_of_smul_add_derivative {c : ℂ} (hc : c ≠ 0) {p : ℂ[X]}
    (h : c • p + derivative p = 0) : p = 0 := by
  by_contra hp
  have h1 := congrArg (fun q : ℂ[X] => q.coeff p.natDegree) h
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, coeff_derivative,
    coeff_natDegree, Polynomial.coeff_zero, smul_eq_mul,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, add_zero, mul_eq_zero,
    Polynomial.leadingCoeff_eq_zero] at h1
  tauto

/-- The coefficients of a product, when the first factor begins after `e` and the second at `q`. -/
theorem coeff_mul_eq_sum_range {R : Type*} [CommRing R] {θ m : R⸨X⸩} {e q : ℤ}
    (hθ : ∀ j ≤ e, θ.coeff j = 0) (hm : ∀ k < q, m.coeff k = 0) (i : ℕ) :
    (θ * m).coeff (q + i + e) =
      ∑ b ∈ Finset.range i, θ.coeff (e + i - b) * m.coeff (q + b) := by
  rw [HahnSeries.coeff_mul]
  let j : ℕ ↪ ℤ × ℤ := ⟨fun b => (e + i - b, q + b), fun a b h => by
    simpa using (Prod.ext_iff.1 h).2⟩
  refine (Finset.sum_subset (s₂ := (Finset.range i).map j) (fun x hx => ?_)
    fun x hx hx' => ?_).trans (Finset.sum_map _ _ _)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hx
    have h4 : e < x.1 := not_le.1 fun h => h1 (hθ _ h)
    have h5 : q ≤ x.2 := not_lt.1 fun h => h2 (hm _ h)
    refine Finset.mem_map.2 ⟨(x.2 - q).toNat, Finset.mem_range.2 (by omega), ?_⟩
    ext
    · change e + i - ((x.2 - q).toNat : ℤ) = x.1
      omega
    · change q + ((x.2 - q).toNat : ℤ) = x.2
      omega
  · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hx
    by_contra h
    refine hx' (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, ?_⟩)
    change e + i - (b : ℤ) + (q + b) = _
    ring

/-- The coefficients of the same product before `q + e` vanish. -/
theorem coeff_mul_eq_zero {R : Type*} [CommRing R] {θ m : R⸨X⸩} {e q : ℤ}
    (hθ : ∀ j ≤ e, θ.coeff j = 0) (hm : ∀ k < q, m.coeff k = 0) {k : ℤ} (hk : k < q) :
    (θ * m).coeff (k + e) = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have h := (Finset.mem_antidiagonal.1 hx).2.2
  rcases le_or_gt x.1 e with h1 | h1
  · rw [hθ _ h1, zero_mul]
  · rw [hm _ (by omega), mul_zero]

/-- `∂/∂ℓ` as a derivation of `ℂ[ℓ]`. -/
abbrev logDerivation : Derivation ℂ ℂ[X] ℂ[X] := Polynomial.derivative'

/-- **Primitives.** The connection `∇ m = ∂m + θ m` is onto if `θ` begins after `e`. If `∇ m` begins
at `q + e` with `q ≤ 0`, then `m` can begin at `q`, and its constant term is free. -/
theorem exists_primitive (α : ℂ) {e : ℤ} {θ : ℂ[X]⸨X⸩} (hθ : ∀ j ≤ e, θ.coeff j = 0)
    {f : ℂ[X]⸨X⸩} {q : ℤ} (hq : q ≤ 0) (hf : ∀ k < q, f.coeff (k + e) = 0) (v : ℂ) :
    ∃ m, shiftDeriv logDerivation α e m + θ * m = f ∧ (∀ k < q, m.coeff k = 0) ∧
      (m.coeff 0).coeff 0 = v := by
  choose p hp hpv using fun c r => exists_polynomial_primitive c r v
  let Q : (i : ℕ) → ((b : ℕ) → b < i → ℂ[X]) → ℂ[X] := fun i g => p (α * (q + i : ℤ))
    (f.coeff (q + i + e) - ∑ b : Finset.range i,
      θ.coeff (e + i - b) * g b (Finset.mem_range.1 b.2))
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ[X], ∀ i, g i = Q i fun b _ => g b :=
    ⟨wellFounded_lt.fix Q, fun i => wellFounded_lt.fix_eq Q i⟩
  let m : ℂ[X]⸨X⸩ := ofSuppBddBelow (fun k => if q ≤ k then g (k - q).toNat else 0)
    ⟨q, fun k hk => not_lt.1 fun h => hk (ite_eq_right (not_le.2 h))⟩
  have hm : ∀ i : ℕ, m.coeff (q + i) = g i := fun i =>
    (congrFun coeff_ofSuppBddBelow _).trans (by simp)
  have hm0 : ∀ k < q, m.coeff k = 0 := fun k hk =>
    (congrFun coeff_ofSuppBddBelow _).trans (ite_eq_right (not_le.2 hk))
  refine ⟨m, ?_, hm0, ?_⟩
  · ext1
    funext n
    obtain ⟨k, rfl⟩ : ∃ k, n = k + e := ⟨n - e, by ring⟩
    rw [HahnSeries.coeff_add, coeff_shiftDeriv]
    rcases lt_or_ge k q with hk | hk
    · rw [hf k hk, hm0 k hk, coeff_mul_eq_zero hθ hm0 hk]
      simp
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = q + i := ⟨(k - q).toNat, by omega⟩
      rw [coeff_mul_eq_sum_range hθ hm0, hm]
      simp only [hm]
      have h1 := hp (α * (q + i : ℤ)) (f.coeff (q + i + e) - ∑ b : Finset.range i,
        θ.coeff (e + i - b) * g b)
      rw [← Finset.sum_coe_sort]
      change _ + derivative (g i) + _ = _
      have h2 : g i = p (α * (q + i : ℤ)) (f.coeff (q + i + e) - ∑ b : Finset.range i,
        θ.coeff (e + i - b) * g b) := hg i
      rw [← h2] at h1
      rw [h1, sub_add_cancel]
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, q + i = 0 := ⟨(-q).toNat, by omega⟩
    rw [← hi, hm, hg i]
    exact hpv _ _ (by rw [hi, Int.cast_zero, mul_zero])

/-- If `m` begins at `k ≠ 0`, then `∇ m` begins at `k + e`. -/
theorem coeff_order_add_ne_zero {α : ℂ} (hα : α ≠ 0) {e : ℤ} {θ : ℂ[X]⸨X⸩}
    (hθ : ∀ j ≤ e, θ.coeff j = 0) {m : ℂ[X]⸨X⸩} (hm : m ≠ 0) (hk : m.order ≠ 0) :
    (shiftDeriv logDerivation α e m + θ * m).coeff (m.order + e) ≠ 0 := by
  intro h
  have h1 := coeff_mul_eq_sum_range hθ (m := m) (q := m.order)
    (fun k hk => coeff_eq_zero_of_lt_order hk) 0
  rw [Nat.cast_zero, add_zero, Finset.sum_range_zero] at h1
  rw [HahnSeries.coeff_add, coeff_shiftDeriv, h1, add_zero] at h
  exact hm (coeff_order_eq_zero.1 <| eq_zero_of_smul_add_derivative
    (mul_ne_zero hα (Int.cast_ne_zero.2 hk)) h)

/-- A constant of the connection with the coefficient `0` at `σ⁰` is zero. -/
theorem eq_zero_of_constant {α : ℂ} (hα : α ≠ 0) {e : ℤ} {θ : ℂ[X]⸨X⸩}
    (hθ : ∀ j ≤ e, θ.coeff j = 0) {m : ℂ[X]⸨X⸩} (h : shiftDeriv logDerivation α e m + θ * m = 0)
    (h0 : m.coeff 0 = 0) : m = 0 := by
  by_contra hm
  refine coeff_order_add_ne_zero hα hθ hm (fun hk => ?_) (by rw [h, HahnSeries.coeff_zero])
  exact hm (coeff_order_eq_zero.1 (hk ▸ h0))

/-- If `∇ m` begins at `q + e` or later and `q ≤ 0`, then `m` begins at `q` or later. -/
theorem coeff_eq_zero_of_primitive {α : ℂ} (hα : α ≠ 0) {e : ℤ} {θ : ℂ[X]⸨X⸩}
    (hθ : ∀ j ≤ e, θ.coeff j = 0) {m : ℂ[X]⸨X⸩} {q : ℤ} (hq : q ≤ 0)
    (h : ∀ k < q, (shiftDeriv logDerivation α e m + θ * m).coeff (k + e) = 0) {k : ℤ}
    (hk : k < q) : m.coeff k = 0 := by
  by_cases hm : m = 0
  · rw [hm, HahnSeries.coeff_zero]
  · refine coeff_eq_zero_of_lt_order (hk.trans_le (not_lt.1 fun hlt => ?_))
    exact coeff_order_add_ne_zero hα hθ hm (hlt.trans_le hq).ne (h _ hlt)

end MolecularGround
