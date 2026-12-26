module

public import MolecularGround.Analysis.RootRegular
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The orders of the multipoles at a root

The positions of the tags depend on a number `t`, as Laurent polynomials. In the coordinates of the
rays the multipoles are then Laurent polynomials in `t` whose coefficients are series in `η` over
the Laurent series in `σ`. This file bounds the exponents that occur, and it computes the terms with
the lowest power of `σ`.
-/

open MvPowerSeries LaurentSeries LaurentPolynomial

@[expose] public noncomputable section

namespace MolecularGround

/-- Laurent polynomials in `t` over the series in `η` and `σ`. -/
def TagRing (ι : Type*) := (MvPowerSeries ι ℂ⸨X⸩)[T;T⁻¹]

instance (ι : Type*) : CommRing (TagRing ι) :=
  inferInstanceAs (CommRing (MvPowerSeries ι ℂ⸨X⸩)[T;T⁻¹])

instance (ι : Type*) : Algebra ℂ (TagRing ι) :=
  inferInstanceAs (Algebra ℂ (MvPowerSeries ι ℂ⸨X⸩)[T;T⁻¹])

variable {ι : Type*} [Fintype ι]

/-- The coefficient of `t^r`. -/
def tCoeff (r : ℤ) : TagRing ι →+ MvPowerSeries ι ℂ⸨X⸩ where
  toFun f := AddMonoidAlgebra.coeff f r
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coefficient of `η^κ σ^p`. -/
def termCoeff (κ : ι →₀ ℕ) (p : ℤ) : MvPowerSeries ι ℂ⸨X⸩ →+ ℂ where
  toFun f := (coeff κ f).coeff p
  map_zero' := by rw [map_zero, HahnSeries.coeff_zero]
  map_add' f g := by rw [map_add, HahnSeries.coeff_add]

/-- Bounds for the exponents in `t^r η^κ σ^p`. -/
def HasDegrees (a b c : ℤ) (f : TagRing ι) : Prop :=
  ∀ r κ p, termCoeff κ p (tCoeff r f) ≠ 0 → |r| ≤ a ∧ -b ≤ p ∧ -c ≤ r + p + 2 * (∑ l, κ l : ℕ)

/-- The coefficient of `t^a σ^(-b)`. -/
def topCoeff (a b : ℤ) : TagRing ι →+ ℂ := (termCoeff 0 (-b)).comp (tCoeff a)

variable {a b c a' b' c' : ℤ} {f g : TagRing ι}

omit [Fintype ι] in
theorem termCoeff_ne_zero {f : MvPowerSeries ι ℂ⸨X⸩} (h : f ≠ 0) :
    ∃ κ p, termCoeff κ p f ≠ 0 := by
  by_contra! h'
  exact h (MvPowerSeries.ext fun κ => HahnSeries.ext (funext fun p => h' κ p))

omit [Fintype ι] in
theorem exists_of_termCoeff_mul {f g : MvPowerSeries ι ℂ⸨X⸩} {κ : ι →₀ ℕ} {p : ℤ}
    (h : termCoeff κ p (f * g) ≠ 0) : ∃ κ₁ κ₂ p₁ p₂, κ₁ + κ₂ = κ ∧ p₁ + p₂ = p ∧
      termCoeff κ₁ p₁ f ≠ 0 ∧ termCoeff κ₂ p₂ g ≠ 0 := by
  classical
  by_contra! h'
  refine h ?_
  change (coeff κ (f * g)).coeff p = 0
  rw [coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun z hz => ?_
  by_cases h1 : (coeff x.1 f).coeff z.1 = 0
  · rw [h1, zero_mul]
  · exact mul_eq_zero_of_right _ (h' x.1 x.2 z.1 z.2
      (Finset.HasAntidiagonal.mem_antidiagonal.1 hx) (Finset.mem_antidiagonal.1 hz).2.2 h1)

omit [Fintype ι] in
theorem termCoeff_algebraMap [DecidableEq ι] (z : ℂ) (r : ℤ) (κ : ι →₀ ℕ) (p : ℤ) :
    termCoeff κ p (tCoeff r (algebraMap ℂ (TagRing ι) z)) =
      if r = 0 ∧ κ = 0 ∧ p = 0 then z else 0 := by
  have h : tCoeff r (algebraMap ℂ (TagRing ι) z) =
      if r = 0 then algebraMap ℂ (MvPowerSeries ι ℂ⸨X⸩) z else 0 :=
    LaurentPolynomial.C_apply (algebraMap ℂ (MvPowerSeries ι ℂ⸨X⸩) z) r
  by_cases hr : r = 0
  · rw [h, ite_eq_left hr, MvPowerSeries.algebraMap_apply]
    change (coeff κ (C (algebraMap ℂ ℂ⸨X⸩ z))).coeff p = _
    rw [coeff_C]
    by_cases hκ : κ = 0
    · rw [ite_eq_left hκ, algebraMap_laurent, HahnSeries.C_apply, HahnSeries.coeff_single]
      simp only [hr, hκ, true_and]
      congr
    · rw [ite_eq_right hκ, ite_eq_right fun h' => hκ h'.2.1, HahnSeries.coeff_zero]
  · rw [h, ite_eq_right hr, map_zero, ite_eq_right fun h' => hr h'.1]

omit [Fintype ι] in
theorem tCoeff_mul (f g : TagRing ι) (r : ℤ) : tCoeff r (f * g) =
    (AddMonoidAlgebra.coeff f).sum fun r₁ f₁ => (AddMonoidAlgebra.coeff g).sum fun r₂ f₂ =>
      if r₁ + r₂ = r then f₁ * f₂ else 0 := AddMonoidAlgebra.coeff_mul _ _ _

namespace HasDegrees

theorem mono (h : HasDegrees a b c f) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    HasDegrees a' b' c' f := fun r κ p h' => by
  have := h r κ p h'
  omega

theorem zero : HasDegrees a b c (0 : TagRing ι) := fun _ _ _ h => absurd (map_zero _) h

theorem add (hf : HasDegrees a b c f) (hg : HasDegrees a b c g) : HasDegrees a b c (f + g) :=
  fun r κ p h => by
    by_cases h1 : termCoeff κ p (tCoeff r f) = 0
    · exact hg r κ p fun h2 => h (by rw [map_add, map_add, h1, h2, add_zero])
    · exact hf r κ p h1

theorem neg (hf : HasDegrees a b c f) : HasDegrees a b c (-f) := fun r κ p h =>
  hf r κ p fun h1 => h (by rw [map_neg, map_neg, h1, neg_zero])

theorem sub (hf : HasDegrees a b c f) (hg : HasDegrees a b c g) : HasDegrees a b c (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {α : Type*} {s : Finset α} {f : α → TagRing ι} (h : ∀ x ∈ s, HasDegrees a b c (f x)) :
    HasDegrees a b c (∑ x ∈ s, f x) := Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem of_complex (z : ℂ) : HasDegrees 0 0 0 (algebraMap ℂ (TagRing ι) z) := fun r κ p h => by
  classical
  rw [termCoeff_algebraMap] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := ite_ne_right_iff.1 h
  simp

theorem mul (hf : HasDegrees a b c f) (hg : HasDegrees a' b' c' g) :
    HasDegrees (a + a') (b + b') (c + c') (f * g) := by
  classical
  intro r κ p h
  by_contra h'
  refine h ?_
  rw [tCoeff_mul, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun r₁ _ => ?_
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun r₂ _ => ?_
  split_ifs with hr
  · subst hr
    by_contra h1
    obtain ⟨κ₁, κ₂, p₁, p₂, rfl, rfl, h2, h3⟩ := exists_of_termCoeff_mul h1
    have h4 := hf _ _ _ h2
    have h5 := hg _ _ _ h3
    have h6 := abs_add_le r₁ r₂
    refine h' ⟨by omega, by omega, ?_⟩
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    push_cast at h4 h5 ⊢
    omega
  · exact map_zero _

end HasDegrees

theorem topCoeff_mul (hf : HasDegrees a b c f) (hg : HasDegrees a' b' c' g) :
    topCoeff (a + a') (b + b') (f * g) = topCoeff a b f * topCoeff a' b' g := by
  have h1 : UniqueAdd (AddMonoidAlgebra.coeff f).support (AddMonoidAlgebra.coeff g).support a a' :=
    fun r r' hr hr' h => by
      obtain ⟨κ, p, h2⟩ := termCoeff_ne_zero (Finsupp.mem_support_iff.1 hr)
      obtain ⟨κ', p', h3⟩ := termCoeff_ne_zero (Finsupp.mem_support_iff.1 hr')
      have h4 := (le_abs_self r).trans (hf _ _ _ h2).1
      have h5 := (le_abs_self r').trans (hg _ _ _ h3).1
      omega
  have h2 : tCoeff (a + a') (f * g) = tCoeff a f * tCoeff a' g :=
    AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd h1
  have h3 : ((constantCoeff (tCoeff a f) * constantCoeff (tCoeff a' g) : ℂ⸨X⸩)).coeff (-b + -b') =
      topCoeff a b f * topCoeff a' b' g := coeff_mul_first
    (fun k hk => by_contra fun h => absurd (hf a 0 k h).2.1 (by omega))
    fun k hk => by_contra fun h => absurd (hg a' 0 k h).2.1 (by omega)
  rw [← h3, ← map_mul, ← h2, ← neg_add]
  rfl

omit [Fintype ι] in
theorem topCoeff_algebraMap (z : ℂ) : topCoeff 0 0 (algebraMap ℂ (TagRing ι) z) = z := by
  classical
  exact (termCoeff_algebraMap z 0 0 (-0)).trans (ite_eq_left ⟨rfl, rfl, neg_zero⟩)

/-! ### Polynomials in the position of the electron that stays -/

/-- All coefficients have the given bounds. -/
def PolyOrder (a b c : ℤ) (Q : MvPolynomial (Fin 3) (TagRing ι)) : Prop :=
  ∀ m, HasDegrees a b c (Q.coeff m)

/-- The polynomial of the coefficients of `t^a σ^(-b)`. -/
def topPoly (a b : ℤ) : MvPolynomial (Fin 3) (TagRing ι) →+ MvPolynomial (Fin 3) ℂ where
  toFun Q := AddMonoidAlgebra.ofCoeff
    ((AddMonoidAlgebra.coeff Q).mapRange (topCoeff a b) (map_zero _))
  map_zero' := MvPolynomial.ext _ _ fun _ => map_zero (topCoeff (ι := ι) a b)
  map_add' _ _ := MvPolynomial.ext _ _ fun _ => map_add (topCoeff a b) _ _

omit [Fintype ι] in
theorem coeff_topPoly (Q : MvPolynomial (Fin 3) (TagRing ι)) (m : Fin 3 →₀ ℕ) :
    (topPoly a b Q).coeff m = topCoeff a b (Q.coeff m) := rfl

namespace PolyOrder

variable {Q Q' : MvPolynomial (Fin 3) (TagRing ι)}

theorem mono (h : PolyOrder a b c Q) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    PolyOrder a' b' c' Q := fun m => (h m).mono ha hb hc

theorem add (hQ : PolyOrder a b c Q) (hQ' : PolyOrder a b c Q') : PolyOrder a b c (Q + Q') :=
  fun m => (hQ m).add (hQ' m)

theorem sub (hQ : PolyOrder a b c Q) (hQ' : PolyOrder a b c Q') : PolyOrder a b c (Q - Q') :=
  fun m => by
    rw [MvPolynomial.coeff_sub]
    exact (hQ m).sub (hQ' m)

theorem zero : PolyOrder a b c (0 : MvPolynomial (Fin 3) (TagRing ι)) := fun _ => HasDegrees.zero

theorem sum {α : Type*} {s : Finset α} {Q : α → MvPolynomial (Fin 3) (TagRing ι)}
    (h : ∀ x ∈ s, PolyOrder a b c (Q x)) : PolyOrder a b c (∑ x ∈ s, Q x) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem C (hf : HasDegrees a b c f) : PolyOrder a b c (MvPolynomial.C f) := fun m => by
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact HasDegrees.zero

theorem X (j : Fin 3) : PolyOrder 0 0 0 (MvPolynomial.X j : MvPolynomial (Fin 3) (TagRing ι)) :=
  fun m => by
    classical
    rw [MvPolynomial.coeff_X]
    split_ifs
    · exact map_one (algebraMap ℂ (TagRing ι)) ▸ HasDegrees.of_complex 1
    · exact HasDegrees.zero

theorem mul (hQ : PolyOrder a b c Q) (hQ' : PolyOrder a' b' c' Q') :
    PolyOrder (a + a') (b + b') (c + c') (Q * Q') := fun m => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact HasDegrees.sum fun x _ => (hQ x.1).mul (hQ' x.2)

end PolyOrder

omit [Fintype ι] in
theorem topPoly_C (f : TagRing ι) :
    topPoly a b (MvPolynomial.C f) = MvPolynomial.C (topCoeff a b f) :=
  MvPolynomial.ext _ _ fun m => by
    rw [coeff_topPoly, MvPolynomial.coeff_C, MvPolynomial.coeff_C, apply_ite (topCoeff a b),
      map_zero]

theorem topPoly_mul {Q Q' : MvPolynomial (Fin 3) (TagRing ι)} (hQ : PolyOrder a b c Q)
    (hQ' : PolyOrder a' b' c' Q') :
    topPoly (a + a') (b + b') (Q * Q') = topPoly a b Q * topPoly a' b' Q' := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_topPoly, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [topCoeff_mul (hQ x.1) (hQ' x.2), coeff_topPoly, coeff_topPoly]

theorem topPoly_eq_zero {Q : MvPolynomial (Fin 3) (TagRing ι)} (hQ : PolyOrder a b c Q)
    (h : a < a' ∨ b < b') : topPoly a' b' Q = 0 := MvPolynomial.ext _ _ fun m => by
  by_contra h'
  have h1 := hQ m a' 0 (-b') fun h2 => h' h2
  have h2 := le_abs_self a'
  omega

/-! ### The multipoles -/

section Multipole

variable {χ : TagRing ι} {x : Fin 3 → TagRing ι}

theorem PolyOrder.linear (hx : ∀ j, HasDegrees a b c (x j)) :
    PolyOrder a b c (∑ j, MvPolynomial.C (x j) * MvPolynomial.X j) :=
  PolyOrder.sum fun j _ => ((PolyOrder.C (hx j)).mul (PolyOrder.X j)).mono (by omega) (by omega)
    (by omega)

theorem polyOrder_factor {e : ℤ} (hχ : HasDegrees 0 e e χ) (z : ℂ) :
    HasDegrees 0 (2 * e) (2 * e) (algebraMap ℂ (TagRing ι) z * χ ^ 2) :=
  pow_two χ ▸ ((HasDegrees.of_complex z).mul (hχ.mul hχ)).mono (by omega) (by omega) (by omega)

/-- The second term of the recursion. -/
theorem polyOrder_second {h : ℕ} {Q : MvPolynomial (Fin 3) (TagRing ι)} (z : ℂ)
    (hQ : PolyOrder a b c Q) (h0 : h = 0 → z = 0) (h1 : h ≠ 0 → a ≤ a' ∧ b ≤ b' ∧ c ≤ c') :
    PolyOrder a' b' c' (MvPolynomial.C (algebraMap ℂ (TagRing ι) z) *
      (∑ i, MvPolynomial.X i ^ 2) * Q) := by
  by_cases h : h = 0
  · rw [h0 h, map_zero, map_zero, zero_mul, zero_mul]
    exact PolyOrder.zero
  · have h4 : PolyOrder 0 0 0 (∑ i, MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) (TagRing ι)) :=
      PolyOrder.sum fun i _ => pow_two (MvPolynomial.X i : MvPolynomial (Fin 3) (TagRing ι)) ▸
        (PolyOrder.X i).mul (PolyOrder.X i)
    have := h1 h
    exact (((PolyOrder.C (HasDegrees.of_complex z)).mul h4).mul hQ).mono (by omega) (by omega)
      (by omega)

/-- The exponents in the multipoles of one tag. Here `e = 1` if the length of the tag vanishes at
the root, and `e = 0` if not. -/
theorem polyOrder_multipolePoly {e : ℤ} (he0 : 0 ≤ e) (he : e ≤ 1) (hχ : HasDegrees 0 e e χ)
    (hx : ∀ j, HasDegrees 1 0 (1 - 2 * e) (x j)) (h : ℕ) :
    PolyOrder h (e * (2 * h + 1)) (h + e) (multipolePoly χ x h) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero =>
      simpa [multipolePoly] using PolyOrder.C hχ
    | succ h =>
      have h1 := ((PolyOrder.C (HasDegrees.of_complex (ι := ι) (2 * h + 1))).mul
        (PolyOrder.linear hx)).mul (ih h (by omega))
      have h2 := polyOrder_second (h := h) (a' := h + 1) (b' := e * (2 * h + 1))
        (c' := h + 1 - e) (h : ℂ) (ih (h - 1) (by omega)) (by rintro rfl; exact Nat.cast_zero)
        fun h' => ⟨by omega, mul_le_mul_of_nonneg_left (by omega) he0, by omega⟩
      rw [multipolePoly]
      exact ((PolyOrder.C (polyOrder_factor hχ _)).mul ((h1.mono (a' := h + 1)
        (b' := e * (2 * h + 1)) (c' := h + 1 - e) (by omega) (by omega) (by omega)).sub h2)).mono
          (a' := (h + 1 : ℕ)) (b' := e * (2 * (h + 1 : ℕ) + 1)) (c' := (h + 1 : ℕ) + e)
          (by push_cast; omega) (by push_cast; linarith) (by push_cast; linarith)

/-- The terms of lowest order in the multipoles of a tag whose length vanishes at the root. -/
theorem topPoly_multipolePoly (hχ : HasDegrees 0 1 1 χ) (hx : ∀ j, HasDegrees 1 0 (-1) (x j))
    (h : ℕ) :
    topPoly h (2 * h + 1) (multipolePoly χ x h) =
      MvPolynomial.C (topCoeff 0 1 χ * ((h.centralBinom : ℂ) / 4 ^ h)) *
        (∑ j, MvPolynomial.C (2 * topCoeff 0 1 χ ^ 2 * topCoeff 1 0 (x j)) * MvPolynomial.X j) ^
          h := by
  have h0 : ∀ z : ℂ, topPoly 0 0 (MvPolynomial.C (algebraMap ℂ (TagRing ι) z)) =
      MvPolynomial.C z := fun z => by rw [topPoly_C, topCoeff_algebraMap]
  have h1 : ∀ z : ℂ, topPoly 0 2 (MvPolynomial.C (algebraMap ℂ (TagRing ι) z * χ ^ 2)) =
      MvPolynomial.C (z * topCoeff 0 1 χ ^ 2) := fun z => by
    have h2 := topCoeff_mul (HasDegrees.of_complex (ι := ι) z) (hχ.mul hχ)
    have h3 := topCoeff_mul hχ hχ
    rw [topPoly_C, pow_two, pow_two, ← h3]
    exact congrArg _ (h2.trans (congrArg (· * _) (topCoeff_algebraMap z)))
  have h2 : topPoly 1 0 (∑ j, MvPolynomial.C (x j) * MvPolynomial.X j) =
      ∑ j, MvPolynomial.C (topCoeff 1 0 (x j)) * MvPolynomial.X j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => MvPolynomial.ext _ _ fun m => ?_
    classical
    rw [coeff_topPoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, mul_boole, mul_boole, apply_ite (topCoeff 1 0), map_zero]
  induction h with
  | zero => simp [multipolePoly, topPoly_C]
  | succ h ih =>
    have h3 := (PolyOrder.C (HasDegrees.of_complex (ι := ι) (2 * h + 1))).mul (PolyOrder.linear hx)
    have h4 : ∀ h : ℕ, PolyOrder h (2 * h + 1) (h + 1) (multipolePoly χ x h) := fun h =>
      (polyOrder_multipolePoly zero_le_one le_rfl hχ hx h).mono le_rfl (one_mul _).le le_rfl
    have h5 := polyOrder_second (h := h) (a' := h) (b' := 2 * h) (c' := h) (h : ℂ) (h4 (h - 1))
      (by rintro rfl; exact Nat.cast_zero) fun h' => by omega
    have h6 := topPoly_mul h3 (h4 h)
    rw [topPoly_mul (PolyOrder.C (HasDegrees.of_complex (ι := ι) (2 * h + 1)))
      (PolyOrder.linear hx), h0, h2, ih] at h6
    have h7 := topPoly_mul (PolyOrder.C (polyOrder_factor hχ (((h : ℂ) + 1)⁻¹)))
      (((h3.mul (h4 h)).mono (a' := h + 1) (b' := 2 * h + 1) (c' := h + 1) (by omega) (by omega)
        (by omega)).sub (h5.mono (by omega) (by omega) (by omega)))
    have h8 : (0 + 1 + h : ℤ) = h + 1 := by ring
    have h9 : (0 + 0 + (2 * h + 1) : ℤ) = 2 * h + 1 := by ring
    rw [h8, h9] at h6
    rw [map_sub, h6, topPoly_eq_zero h5 (Or.inl (lt_add_one _)), sub_zero, mul_one, h1] at h7
    have h10 : (0 + (h + 1) : ℤ) = (h + 1 : ℕ) := by push_cast; ring
    have h11 : (2 + (2 * h + 1) : ℤ) = 2 * (h + 1 : ℕ) + 1 := by push_cast; ring
    rw [h10, h11] at h7
    have h12 : ∑ j, MvPolynomial.C (2 * topCoeff 0 1 χ ^ 2 * topCoeff 1 0 (x j)) *
        MvPolynomial.X j = MvPolynomial.C (2 * topCoeff 0 1 χ ^ 2) *
          ∑ j, MvPolynomial.C (topCoeff 1 0 (x j)) * MvPolynomial.X j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
    have h13 : ((h : ℂ) + 1)⁻¹ * topCoeff 0 1 χ ^ 2 * (2 * h + 1) *
        (topCoeff 0 1 χ * (h.centralBinom / 4 ^ h)) = topCoeff 0 1 χ *
          ((h + 1).centralBinom / 4 ^ (h + 1)) * (2 * topCoeff 0 1 χ ^ 2) := by
      have h14 : ((h : ℂ) + 1) * (h + 1).centralBinom = 2 * (2 * h + 1) * h.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ h
      have h15 : (h : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
      field_simp
      linear_combination (-2 * topCoeff 0 1 χ ^ 3 * 4 ^ h) * h14
    have h14 := congrArg (MvPolynomial.C (σ := Fin 3)) h13
    rw [map_mul, map_mul, map_mul MvPolynomial.C (topCoeff 0 1 χ * _)] at h14
    rw [multipolePoly, h7, h12, pow_succ (MvPolynomial.C _ * _) h]
    linear_combination (∑ j, MvPolynomial.C (topCoeff 1 0 (x j)) * MvPolynomial.X j) *
      (MvPolynomial.C (2 * topCoeff 0 1 χ ^ 2) *
        ∑ j, MvPolynomial.C (topCoeff 1 0 (x j)) * MvPolynomial.X j) ^ h * h14

end Multipole

/-! ### The Coulomb energy of the tags -/

/-- The value at a point. -/
theorem HasDegrees.eval {Q : MvPolynomial (Fin 3) (TagRing ι)} (hQ : PolyOrder a b c Q)
    (y : Fin 3 → ℂ) :
    HasDegrees a b c (MvPolynomial.eval (fun j => algebraMap ℂ (TagRing ι) (y j)) Q) := by
  rw [MvPolynomial.eval_eq']
  refine HasDegrees.sum fun m _ => ?_
  have h : ∏ j, algebraMap ℂ (TagRing ι) (y j) ^ m j = algebraMap ℂ _ (∏ j, y j ^ m j) := by
    simp only [map_prod, map_pow]
  rw [h]
  exact ((hQ m).mul (HasDegrees.of_complex _)).mono (by omega) (by omega) (by omega)

theorem topCoeff_eval {Q : MvPolynomial (Fin 3) (TagRing ι)} (hQ : PolyOrder a b c Q)
    (y : Fin 3 → ℂ) :
    topCoeff a b (MvPolynomial.eval (fun j => algebraMap ℂ (TagRing ι) (y j)) Q) =
      MvPolynomial.eval y (topPoly a b Q) := by
  have h1 : MvPolynomial.eval y (topPoly a b Q) =
      ∑ m ∈ Q.support, topCoeff a b (Q.coeff m) * ∏ j, y j ^ m j := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (fun m hm => MvPolynomial.mem_support_iff.2 fun h =>
      MvPolynomial.mem_support_iff.1 hm ?_) fun m _ hm => ?_
    · rw [coeff_topPoly, h, map_zero]
    · rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]
  rw [h1, MvPolynomial.eval_eq', map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : ∏ j, algebraMap ℂ (TagRing ι) (y j) ^ m j = algebraMap ℂ _ (∏ j, y j ^ m j) := by
    simp only [map_prod, map_pow]
  have h2 := topCoeff_mul (hQ m) (HasDegrees.of_complex (ι := ι) (∏ j, y j ^ m j))
  rwa [topCoeff_algebraMap, add_zero, add_zero, ← h] at h2

variable {k : ℕ} (mol : Molecule) {χ : Fin k → TagRing ι} {χ' : Fin k → Fin k → TagRing ι}
  {x : Fin k → Fin 3 → TagRing ι} {i₀ : Fin k}

/-- The energy of one tag in the field of the electron that stays and of the nuclei. -/
def oneTagPoly (χ : TagRing ι) (x : Fin 3 → TagRing ι) (h : ℕ) : MvPolynomial (Fin 3) (TagRing ι) :=
  multipolePoly χ x h - MvPolynomial.C (∑ a, algebraMap ℂ (TagRing ι) (mol.charge a) *
    MvPolynomial.eval (fun j => algebraMap ℂ (TagRing ι) (mol.position a j)) (multipolePoly χ x h))

theorem PolyOrder.oneTag {χ : TagRing ι} {x : Fin 3 → TagRing ι} {h : ℕ}
    (hQ : PolyOrder a b c (multipolePoly χ x h)) : PolyOrder a b c (oneTagPoly mol χ x h) :=
  hQ.sub (PolyOrder.C (HasDegrees.sum fun a _ => ((HasDegrees.of_complex _).mul
    (HasDegrees.eval hQ (fun j => mol.position a j))).mono (by omega) (by omega) (by omega)))

theorem topPoly_oneTag {χ : TagRing ι} {x : Fin 3 → TagRing ι} {h : ℕ}
    (hQ : PolyOrder a b c (multipolePoly χ x h)) : topPoly a b (oneTagPoly mol χ x h) =
      topPoly a b (multipolePoly χ x h) - MvPolynomial.C (∑ a', mol.charge a' *
        MvPolynomial.eval (fun j => (mol.position a' j : ℂ))
          (topPoly a b (multipolePoly χ x h))) := by
  rw [oneTagPoly, map_sub, topPoly_C, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun a' _ => ?_
  have h2 := topCoeff_mul (HasDegrees.of_complex (ι := ι) (mol.charge a'))
    (HasDegrees.eval hQ (fun j => mol.position a' j))
  rwa [topCoeff_algebraMap, zero_add, zero_add, topCoeff_eval hQ] at h2

omit [Fintype ι] in
theorem tagPoly_eq (h : ℕ) : tagPoly mol χ χ' x h = ∑ i, oneTagPoly mol (χ i) (x i) h +
    if h = 0 then MvPolynomial.C (∑ i, ∑ j, if i < j then χ' i j else 0) else 0 := rfl

variable (hχ₀ : HasDegrees 0 1 1 (χ i₀)) (hx₀ : ∀ j, HasDegrees 1 0 (-1) (x i₀ j))
  (hχ : ∀ i ≠ i₀, HasDegrees 0 0 0 (χ i)) (hx : ∀ i ≠ i₀, ∀ j, HasDegrees 1 0 1 (x i j))
  (hχ' : ∀ i j, i < j → HasDegrees 0 0 0 (χ' i j))

include hχ hx in
theorem polyOrder_other {i : Fin k} (hi : i ≠ i₀) (h : ℕ) :
    PolyOrder h 0 h (oneTagPoly mol (χ i) (x i) h) :=
  PolyOrder.oneTag mol ((polyOrder_multipolePoly le_rfl zero_le_one (hχ i hi) (hx i hi) h).mono
    le_rfl (zero_mul _).le (add_zero _).le)

include hχ' in
theorem polyOrder_pairs (h : ℕ) : PolyOrder h 0 h
    (if h = 0 then MvPolynomial.C (∑ i, ∑ j, if i < j then χ' i j else 0) else 0) := by
  split_ifs with h0
  · subst h0
    refine PolyOrder.C (HasDegrees.sum fun i _ => HasDegrees.sum fun j _ => ?_)
    split_ifs with hij
    · exact hχ' i j hij
    · exact HasDegrees.zero
  · exact PolyOrder.zero

include hχ₀ hx₀ in
theorem polyOrder_root (h : ℕ) : PolyOrder h (2 * h + 1) (h + 1) (multipolePoly (χ i₀) (x i₀) h) :=
  (polyOrder_multipolePoly zero_le_one le_rfl hχ₀ hx₀ h).mono le_rfl (one_mul _).le le_rfl

include hχ₀ hx₀ hχ hx hχ' in
/-- The exponents in the multipoles, if the length of one tag vanishes at the root. -/
theorem polyOrder_tagPoly (h : ℕ) : PolyOrder h (2 * h + 1) (h + 1) (tagPoly mol χ χ' x h) := by
  refine PolyOrder.add (PolyOrder.sum fun i _ => ?_)
    ((polyOrder_pairs hχ' h).mono le_rfl (by omega) (by omega))
  by_cases hi : i = i₀
  · subst hi
    exact PolyOrder.oneTag mol (polyOrder_root hχ₀ hx₀ h)
  · exact (polyOrder_other mol hχ hx hi h).mono le_rfl (by omega) (by omega)

include hχ₀ hx₀ hχ hx hχ' in
/-- The terms of lowest order come from the tag whose length vanishes. -/
theorem topPoly_tagPoly (h : ℕ) : topPoly h (2 * h + 1) (tagPoly mol χ χ' x h) =
    MvPolynomial.C (topCoeff 0 1 (χ i₀) * ((h.centralBinom : ℂ) / 4 ^ h)) *
      ((∑ j, MvPolynomial.C (2 * topCoeff 0 1 (χ i₀) ^ 2 * topCoeff 1 0 (x i₀ j)) *
          MvPolynomial.X j) ^ h -
        MvPolynomial.C (∑ a, (mol.charge a : ℂ) * (∑ j, 2 * topCoeff 0 1 (χ i₀) ^ 2 *
          topCoeff 1 0 (x i₀ j) * (mol.position a j : ℂ)) ^ h)) := by
  rw [tagPoly_eq, map_add, topPoly_eq_zero (polyOrder_pairs hχ' h) (Or.inr (by omega)), add_zero,
    map_sum, Finset.sum_eq_single i₀ (fun i _ hi => topPoly_eq_zero (polyOrder_other mol hχ hx hi h)
      (Or.inr (by omega))) fun h => absurd (Finset.mem_univ _) h,
    topPoly_oneTag mol (polyOrder_root hχ₀ hx₀ h), topPoly_multipolePoly hχ₀ hx₀]
  simp only [map_mul (MvPolynomial.eval _), map_pow (MvPolynomial.eval _), MvPolynomial.eval_C,
    map_sum (MvPolynomial.eval _), MvPolynomial.eval_X]
  rw [mul_sub, ← map_mul, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun a _ => by ring

end MolecularGround
