module

public import MolecularGround.Analysis.RootOperators
public import MolecularGround.Analysis.SeriesParameter

/-!
# From orders in `λ` to a level series

Near the root a formal solution is a sum of `λ⁻ⁿ Φₙ(σ)`, where `σ² = w` is the parameter of the ray.
With the variable `s = λ w` the term `λ⁻ⁿ σᵏ` becomes `λ^{-j/2} s^{k/2}` with `j = 2n + k`. This
file sorts the equations in this way. An operator is a sum of `λ⁻ᵍ tʳ C ∂^q/∂w^q ∂^ν/∂η^ν` with the
coefficients `C` in a `LevelForm`.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {d : ℕ}

/-! ### Single operations -/

/-- The derivative `∂^ν/∂η^ν`. -/
def jetDeriv {A : Type*} [CommRing A] (ν : Fin d →₀ ℕ) (F : MvPowerSeries (Fin d) A) :
    MvPowerSeries (Fin d) A := fun κ =>
  (∏ i, ((κ + ν) i).descFactorial (ν i) : ℕ) • coeff (κ + ν) F

theorem coeff_jetDeriv {A : Type*} [CommRing A] (ν : Fin d →₀ ℕ) (F : MvPowerSeries (Fin d) A)
    (κ : Fin d →₀ ℕ) : coeff κ (jetDeriv ν F) =
      (∏ i, ((κ + ν) i).descFactorial (ν i) : ℕ) • coeff (κ + ν) F := rfl

/-- The coefficients of `σᵖ η^κ` in a polynomial in `y`. -/
def pick (κ : Fin d →₀ ℕ) (p : ℤ) (Q : MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ m ∈ Q.support, MvPolynomial.monomial m ((coeff κ (Q.coeff m)).coeff p)

theorem coeff_pick (κ : Fin d →₀ ℕ) (p : ℤ) (Q : MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩))
    (m : Fin 3 →₀ ℕ) : (pick κ p Q).coeff m = (coeff κ (Q.coeff m)).coeff p := by
  classical
  rw [pick, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro m' _ h
    rw [MvPolynomial.coeff_monomial, ite_eq_right h]
  · intro h
    rw [MvPolynomial.notMem_support_iff.1 h, map_zero, HahnSeries.coeff_zero, map_zero]
    rfl

theorem mulMap_pick {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] E →ₗ[ℂ] E) (κ : Fin d →₀ ℕ) (p : ℤ)
    (Q : MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)) (v : E) : B (pick κ p Q) v =
      ∑ m ∈ Q.support, (coeff κ (Q.coeff m)).coeff p • B (MvPolynomial.monomial m 1) v := by
  rw [pick, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_one ((coeff κ (Q.coeff m)).coeff p), ← smul_eq_mul, ← MvPolynomial.smul_monomial,
    map_smul, LinearMap.smul_apply, smul_eq_mul, mul_one]

/-- The coefficients of a product, with a bound for the exponents that contribute. -/
theorem coeff_laurent_mul {R : Type*} [CommRing R] {f g : R⸨X⸩} {k : ℤ} (s : Finset ℤ)
    (h : ∀ p ∉ s, f.coeff p = 0 ∨ g.coeff (k - p) = 0) :
    (f * g).coeff k = ∑ p ∈ s, f.coeff p * g.coeff (k - p) := by
  rw [HahnSeries.coeff_mul]
  let j : ℤ ↪ ℤ × ℤ := ⟨fun p => (p, k - p), fun a b h => (Prod.ext_iff.1 h).1⟩
  refine (Finset.sum_subset (s₂ := s.map j) (fun x hx => ?_) fun x hx hx' => ?_).trans
    (Finset.sum_map _ _ _)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hx
    have h4 : x.2 = k - x.1 := by omega
    refine Finset.mem_map.2 ⟨x.1, by_contra fun h5 => ?_, Prod.ext rfl h4.symm⟩
    rcases h _ h5 with h6 | h6
    · exact h1 h6
    · exact h2 (h4 ▸ h6)
  · obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hx
    by_contra h
    exact hx' (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h,
      add_sub_cancel _ _⟩)

/-! ### The new order -/

/-- The coefficient of `λ^{-j/2} s^{k/2} (log s)ᵃ η^δ` in `∑ λ⁻ⁿ G n`. -/
def regroup (G : ℤ → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩) (j : ℤ) : Coefficients d ℂ :=
  fun δ k a => if Even (j - k) then ((coeff δ (G ((j - k) / 2))).coeff k).coeff a else 0

theorem regroup_eq (G : ℤ → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩) {j k n : ℤ}
    (h : j = 2 * n + k) (δ : Fin d →₀ ℕ) (a : ℕ) :
    regroup G j δ k a = ((coeff δ (G n)).coeff k).coeff a := by
  have h1 : j - k = 2 * n := by omega
  rw [regroup, h1, ite_eq_left (even_two_mul n), Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The derivatives in `w` become derivatives in `s`. -/
theorem coeff_iterate_rootDeriv (G : ℤ → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩) (n : ℤ)
    (δ : Fin d →₀ ℕ) (q : ℕ) : ∀ (k : ℤ) (a : ℕ),
      ((coeff δ ((coeffMap Rays.rootDeriv)^[q] (G n))).coeff k).coeff a =
        (seriesD ^ q) (regroup G (2 * n + k + 2 * q) δ) k a := by
  induction q with
  | zero =>
    intro k a
    rw [pow_zero, one_apply_eq_self, regroup_eq G (n := n) (by push_cast; ring)]
    rfl
  | succ q ih =>
    intro k a
    have h1 : 2 * n + k + 2 * ((q + 1 : ℕ) : ℤ) = 2 * n + (k + 2) + 2 * q := by push_cast; ring
    rw [Function.iterate_succ_apply', coeff_coeffMap, pow_succ', h1]
    change _ = seriesDeriv 0 _ k a
    rw [seriesDeriv_zero_apply, ← ih, ← ih]
    have h2 := coeff_shiftDeriv logDerivation (1 / 2) (-2)
      (coeff δ ((coeffMap Rays.rootDeriv)^[q] (G n))) (k + 2)
    rw [add_neg_cancel_right] at h2
    refine (congrArg (fun p => p.coeff a) h2).trans ?_
    rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply]
    change _ + (Polynomial.derivative _).coeff a = _
    rw [Polynomial.coeff_derivative, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

theorem regroup_eq_zero_of_neg {G : ℤ → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩}
    (hG : ∀ n, StartsAt (-2 * n) (G n)) {j : ℤ} (hj : j < 0) : regroup G j = 0 := by
  funext δ k a
  rw [regroup]
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    rw [hG _ δ k (by omega), Polynomial.coeff_zero]
    rfl
  · rfl

/-- One operator applied to a formal solution. -/
theorem coeff_mul_jet {G : ℤ → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩}
    (hG : ∀ n, StartsAt (-2 * n) (G n)) {f : MvPowerSeries (Fin d) ℂ⸨X⸩} {g q : ℕ}
    (hf : ∀ κ p, (coeff κ f).coeff p ≠ 0 → 1 ≤ 2 * (g : ℤ) + p - 2 * q) (ν δ : Fin d →₀ ℕ)
    {j : ℕ} {n k : ℤ} (hj : (j : ℤ) = 2 * n + k) (a : ℕ) :
    ((coeff δ (map polyMap f *
      jetDeriv ν ((coeffMap Rays.rootDeriv)^[q] (G (n - g))))).coeff k).coeff a =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal δ, ∑ i ∈ Finset.Icc 1 j,
        (coeff x.1 f).coeff (i - 2 * g + 2 * q) *
          ((∏ i, ((x.2 + ν) i).descFactorial (ν i) : ℕ) *
            (seriesD ^ q) (regroup G (j - i) (x.2 + ν)) (k - (i - 2 * g + 2 * q)) a) := by
  let e : ℕ ↪ ℤ := ⟨fun i => i - 2 * g + 2 * q, fun a b h => by
    have h1 : (a : ℤ) - 2 * g + 2 * q = b - 2 * g + 2 * q := h
    omega⟩
  let H := (coeffMap Rays.rootDeriv)^[q] (G (n - g))
  have h1 : ∀ κ p, ((coeff κ H).coeff (k - p)).coeff a =
      (seriesD ^ q) (regroup G (j - (2 * g + p - 2 * q)) κ) (k - p) a := fun κ p => by
    rw [coeff_iterate_rootDeriv, show 2 * (n - g) + (k - p) + 2 * (q : ℤ) =
      j - (2 * g + p - 2 * q) by rw [hj]; ring]
  rw [coeff_mul, HahnSeries.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_jetDeriv, coeff_laurent_mul ((Finset.Icc 1 j).map e),
    Finset.sum_map, Polynomial.finsetSum_coeff]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [polyMap, coeff_laurentMap, Polynomial.coeff_C_mul, HahnSeries.coeff_smul,
      AddMonoidAlgebra.coeff_smul_apply, h1, nsmul_eq_mul]
    have h2 : (j : ℤ) - (2 * g + e i - 2 * q) = j - i := by
      change (j : ℤ) - (2 * g + (i - 2 * g + 2 * q) - 2 * q) = _
      ring
    rw [h2]
    rfl
  · intro p hp
    by_cases h2 : (coeff x.1 f).coeff p = 0
    · rw [polyMap, coeff_laurentMap, h2, map_zero]
      exact .inl rfl
    · right
      have h3 := hf _ _ h2
      have h4 : (j : ℤ) - (2 * g + p - 2 * q) < 0 := by
        by_contra h4
        refine hp (Finset.mem_map.2 ⟨(2 * g + p - 2 * q).toNat, Finset.mem_Icc.2 (by omega), ?_⟩)
        change (((2 * g + p - 2 * q).toNat : ℕ) : ℤ) - 2 * g + 2 * q = p
        omega
      rw [HahnSeries.coeff_smul]
      refine smul_eq_zero_of_right _ (AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_))
      have h5 : ∀ a, ((coeff (x.2 + ν) H).coeff (k - p)).coeff a = 0 := fun a => by
        rw [coeff_iterate_rootDeriv, show 2 * (n - g) + (k - p) + 2 * (q : ℤ) =
          j - (2 * g + p - 2 * q) by rw [hj]; ring, regroup_eq_zero_of_neg hG h4]
        change (seriesD ^ q) 0 _ _ = 0
        rw [map_zero]
        rfl
      exact h5 a

/-! ### Operators -/

/-- The coefficients `C q ν g r` of the operators `λ⁻ᵍ tʳ C ∂^q/∂w^q ∂^ν/∂η^ν`. -/
abbrev LevelForm (d : ℕ) :=
  ℕ → (Fin d →₀ ℕ) → ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)

namespace LevelForm

/-- The term `λ^{-i/2} s^{p/2}` comes from `λ⁻ᵍ σᵖ ∂^q/∂w^q` with `i = 2g + p - 2q`. Only the powers
of `η` up to the order `J` are kept. -/
def toOperator (c : LevelForm d) (J i : ℕ) : LevelOperator d := fun x =>
  if ∑ l, x.jetPower l ≤ J ∧ Even ((i : ℤ) - x.sPower) then
    pick x.jetPower x.sPower
      (c x.sOrder x.jetOrder (((i : ℤ) - x.sPower) / 2 + x.sOrder).toNat x.tPower) else 0

/-- Bounds for the exponents that occur. `T` contains the derivatives. -/
structure IsBounded (c : LevelForm d) (T : Finset (ℕ × (Fin d →₀ ℕ))) : Prop where
  support : ∀ q ν, (q, ν) ∉ T → c q ν = 0
  tPower : ∀ q ν g r, c q ν g r ≠ 0 → |r| < g
  decay : ∀ q ν g r m κ p, (coeff κ ((c q ν g r).coeff m)).coeff p ≠ 0 →
    -(g : ℤ) ≤ r + p + 2 * (∑ l, κ l : ℕ)
  order : ∀ q ν g r m κ p, (coeff κ ((c q ν g r).coeff m)).coeff p ≠ 0 →
    1 ≤ 2 * (g : ℤ) + p - 2 * q ∧ ∑ l, ν l ≤ 2 * (g : ℤ) + p - 2 * q ∧
      (2 * (g : ℤ) + p - 2 * q = 1 → q = 0 ∧ ν = 0)

/-- The operators applied to a formal solution, in the order `n`. -/
def act (c : LevelForm d) (T : Finset (ℕ × (Fin d →₀ ℕ))) (t₀ : ℂ) (N : ℕ)
    (Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩) (n : ℤ)
    (ψ : Module.Dual ℂ expDecaying) : MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩ :=
  ∑ s ∈ T, ∑ g ∈ Finset.range (N + 1), ∑ r ∈ Finset.Icc (-N : ℤ) N,
    C (polyMap (algebraMap ℂ _ (t₀ ^ r))) *
      polyAct mulMap ((c s.1 s.2 g r).map (map polyMap))
        (fun ψ => jetDeriv s.2 ((coeffMap Rays.rootDeriv)^[s.1] (Φ (n - g) ψ))) ψ

variable {c : LevelForm d} {T : Finset (ℕ × (Fin d →₀ ℕ))} {t₀ : ℂ} {N J : ℕ}
  {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩}
  {F : ℕ → Coefficients d expDecaying}

theorem exists_coeff_of_toOperator {i : ℕ} {x : OperatorExponents d}
    (h : c.toOperator J i x ≠ 0) : ∃ g : ℕ, ∃ m, ∑ l, x.jetPower l ≤ J ∧
      ((g = 0 ∧ (i : ℤ) - x.sPower + 2 * x.sOrder ≤ 0) ∨
        (i : ℤ) = 2 * g + x.sPower - 2 * x.sOrder) ∧
      (coeff x.jetPower ((c x.sOrder x.jetOrder g x.tPower).coeff m)).coeff x.sPower ≠ 0 := by
  rw [toOperator] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.1 h
  have h4 := Int.two_mul_ediv_two_of_even h2
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 h3
  rw [coeff_pick] at hm
  exact ⟨_, m, h1, by omega, hm⟩

/-- The exponents of the operators at a root. -/
theorem IsBounded.exists_order (hc : c.IsBounded T) {i : ℕ} {x : OperatorExponents d}
    (h : c.toOperator J i x ≠ 0) : ∃ g : ℕ, (i : ℤ) = 2 * g + x.sPower - 2 * x.sOrder ∧
      |x.tPower| < g ∧ -(g : ℤ) ≤ x.tPower + x.sPower + 2 * (∑ l, x.jetPower l : ℕ) ∧
      ∑ l, x.jetPower l ≤ J ∧ ∑ l, x.jetOrder l ≤ i ∧ (i = 1 → x.sOrder = 0 ∧ x.jetOrder = 0) ∧
      (x.sOrder, x.jetOrder) ∈ T := by
  obtain ⟨g, m, h1, h2, h3⟩ := exists_coeff_of_toOperator h
  have h4 : c x.sOrder x.jetOrder g x.tPower ≠ 0 := fun h => h3 (by rw [h]; rfl)
  have h5 := hc.tPower _ _ _ _ h4
  have h6 := abs_nonneg x.tPower
  have h7 : (i : ℤ) = 2 * g + x.sPower - 2 * x.sOrder := by omega
  have h8 := hc.order _ _ _ _ _ _ _ h3
  rw [← h7] at h8
  exact ⟨g, h7, h5, hc.decay _ _ _ _ _ _ _ h3, h1, by exact_mod_cast h8.2.1,
    fun hi => h8.2.2 (by exact_mod_cast hi),
    by_contra fun h => h4 (by rw [hc.support _ _ h]; rfl)⟩

theorem IsBounded.isLevelOperator (hc : c.IsBounded T) : IsLevelOperator (c.toOperator J) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, ∀ s ∈ T, s.1 ≤ Q := ⟨T.sup Prod.fst, fun s hs => Finset.le_sup hs⟩
  refine ⟨fun i => ⟨-(i + 2 * Q + 2 * J), fun x hx => ?_⟩, fun i r κ => ?_,
    fun i x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨g, h1, h2, h3, h4, -, -, h5⟩ := hc.exists_order hx
    have h6 := hQ _ h5
    have h7 := abs_lt.1 h2
    dsimp only at h6
    omega
  · refine ((Finset.Icc (-(2 * |r| + i + 4 * Q + 4 * J)) ((i : ℤ) + 2 * Q) ×ˢ T).finite_toSet.image
      fun z => (⟨r, κ, z.1, z.2.1, z.2.2⟩ : OperatorExponents d)).subset ?_
    rintro x ⟨hx, rfl, rfl⟩
    obtain ⟨g, h1, h2, h3, h4, -, -, h5⟩ := hc.exists_order hx
    have h6 := hQ _ h5
    have h7 := le_abs_self x.tPower
    dsimp only at h6
    exact ⟨(x.sPower, x.sOrder, x.jetOrder),
      Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 (by dsimp only; omega), h5⟩), rfl⟩
  · obtain ⟨g, -, -, -, -, h, -⟩ := hc.exists_order hx
    exact h
  · obtain ⟨g, -, -, -, -, -, h, -⟩ := hc.exists_order hx
    exact h rfl

/-- High powers of `s` occur only with small powers of `t`. -/
theorem IsBounded.growth (hc : c.IsBounded T) (i : ℕ) : ∀ᶠ C : ℤ in Filter.atTop, ∀ x,
    c.toOperator J i x ≠ 0 → x.sPower + 2 * |x.tPower| ≤ C := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, ∀ s ∈ T, s.1 ≤ Q := ⟨T.sup Prod.fst, fun s hs => Finset.le_sup hs⟩
  filter_upwards [Filter.eventually_ge_atTop ((i : ℤ) + 2 * Q)] with C hC x hx
  obtain ⟨g, h1, h2, -, -, -, -, h5⟩ := hc.exists_order hx
  have h6 := hQ _ h5
  dsimp only at h6
  omega

/-- The exponents of one term. -/
def exponents (i : ℕ) (z : (ℕ × (Fin d →₀ ℕ)) × ℕ × ℤ × ((Fin d →₀ ℕ) × (Fin d →₀ ℕ))) :
    OperatorExponents d :=
  ⟨z.2.2.1, z.2.2.2.1, i - 2 * z.2.1 + 2 * z.1.1, z.1.1, z.1.2⟩

theorem map_seriesD {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    (ψ : E →ₗ[ℂ] E') (q : ℕ) (f : ℤ → ℕ → E) : ∀ k a,
    ψ ((seriesD ^ q) f k a) = (seriesD ^ q) (fun k a => ψ (f k a)) k a := by
  induction q with
  | zero => exact fun k a => rfl
  | succ q ih =>
    intro k a
    rw [pow_succ', pow_succ']
    change ψ (seriesDeriv 0 _ k a) = seriesDeriv 0 _ k a
    rw [seriesDeriv_zero_apply, seriesDeriv_zero_apply, map_add, map_smul, map_smul, ih, ih]

theorem toOperator_exponents {i : ℕ} {z : (ℕ × (Fin d →₀ ℕ)) × ℕ × ℤ × (Fin d →₀ ℕ) × (Fin d →₀ ℕ)}
    (hz : ∑ l, z.2.2.2.1 l ≤ J) : c.toOperator J i (exponents i z) =
      pick z.2.2.2.1 (i - 2 * z.2.1 + 2 * z.1.1) (c z.1.1 z.1.2 z.2.1 z.2.2.1) := by
  have h1 : (i : ℤ) - (i - 2 * z.2.1 + 2 * z.1.1) = 2 * (z.2.1 - z.1.1) := by ring
  rw [toOperator]
  simp only [exponents, h1]
  rw [ite_eq_left ⟨hz, even_two_mul _⟩, Int.mul_ediv_cancel_left _ two_ne_zero, sub_add_cancel,
    Int.toNat_natCast]

/-- One term with the monomial `m` in `y`. -/
def monomialTerm (c : LevelForm d) (t₀ : ℂ)
    (Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩) (j : ℕ) (k : ℤ)
    (a : ℕ) (ψ : Module.Dual ℂ expDecaying) (i : ℕ)
    (z : (ℕ × (Fin d →₀ ℕ)) × ℕ × ℤ × ((Fin d →₀ ℕ) × (Fin d →₀ ℕ))) (m : Fin 3 →₀ ℕ) : ℂ :=
  t₀ ^ z.2.2.1 * ((coeff z.2.2.2.1 ((c z.1.1 z.1.2 z.2.1 z.2.2.1).coeff m)).coeff
      (i - 2 * z.2.1 + 2 * z.1.1) *
    ((∏ i, ((z.2.2.2.2 + z.1.2) i).descFactorial (z.1.2 i) : ℕ) *
      (seriesD ^ z.1.1) (regroup (fun n => Φ n (ψ ∘ₗ mulMap (MvPolynomial.monomial m 1)))
        (j - i) (z.2.2.2.2 + z.1.2)) (k - (i - 2 * z.2.1 + 2 * z.1.1)) a))

theorem coeff_act (hc : c.IsBounded T) (hstart : ∀ n ψ, StartsAt (-2 * n) (Φ n ψ)) {j : ℕ}
    {n k : ℤ} (hj : (j : ℤ) = 2 * n + k) (δ : Fin d →₀ ℕ) (a : ℕ) (ψ : Module.Dual ℂ expDecaying) :
    ((coeff δ (c.act T t₀ N Φ n ψ)).coeff k).coeff a =
      ∑ z ∈ T ×ˢ Finset.range (N + 1) ×ˢ Finset.Icc (-N : ℤ) N ×ˢ
        Finset.HasAntidiagonal.antidiagonal δ, ∑ m ∈ (c z.1.1 z.1.2 z.2.1 z.2.2.1).support,
          ∑ i ∈ Finset.Icc 1 j, c.monomialTerm t₀ Φ j k a ψ i z m := by
  let ℓ : MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩ →+ ℂ :=
    { toFun := fun f => ((coeff δ f).coeff k).coeff a
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun f g => by rw [map_add]; rfl }
  change ℓ _ = _
  simp only [act, map_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [polyAct_eq_sum (s := (c s.1 s.2 g r).support), Finset.mul_sum, map_sum, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun m _ => ?_
    change ((coeff δ (C (polyMap _) * _)).coeff k).coeff a = _
    rw [coeff_C_mul, algebraMap_laurent, polyMap_C, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_map,
      coeff_mul_jet (fun n => hstart n _) (fun κ p h => (hc.order _ _ _ _ _ _ _ h).1) _ _ hj,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  · intro m hm
    rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.1 hm, map_zero]

/-- The terms of the operator, applied to a level series. -/
theorem apply_termMap (hF : ∀ (j : ℕ) δ k a (ψ : Module.Dual ℂ expDecaying), ψ (F j δ k a) =
      regroup (fun n => Φ n ψ) j δ k a) {i j : ℕ} (hij : i ≤ j) {δ : Fin d →₀ ℕ}
    (hδ : ∑ l, δ l ≤ J) (k : ℤ) (a : ℕ) (ψ : Module.Dual ℂ expDecaying)
    {z : (ℕ × (Fin d →₀ ℕ)) × ℕ × ℤ × (Fin d →₀ ℕ) × (Fin d →₀ ℕ)}
    (hz : z.2.2.2.1 + z.2.2.2.2 = δ) :
    ψ (t₀ ^ (exponents i z).tPower • termMap (exponents i z)
      (mulMap (c.toOperator J i (exponents i z))) (F (j - i)) δ k a) =
      ∑ m ∈ (c z.1.1 z.1.2 z.2.1 z.2.2.1).support, c.monomialTerm t₀ Φ j k a ψ i z m := by
  have h1 : (exponents i z).jetPower ≤ δ := hz ▸ le_self_add
  have h2 : ∑ l, z.2.2.2.1 l ≤ J := (Finset.sum_le_sum fun l _ => h1 l).trans hδ
  have h3 : δ - (exponents i z).jetPower = z.2.2.2.2 := by
    rw [← hz]
    exact add_tsub_cancel_left _ _
  rw [map_smul, termMap_apply h1, map_smul, toOperator_exponents h2, mulMap_pick, map_sum,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h4 := map_seriesD (ψ ∘ₗ mulMap (MvPolynomial.monomial m 1)) (exponents i z).sOrder
    (F (j - i) (δ - (exponents i z).jetPower + (exponents i z).jetOrder))
    (k - (exponents i z).sPower) a
  rw [map_smul, smul_eq_mul]
  refine (congrArg (fun x => t₀ ^ _ * (jetFactor δ _ * (_ * x))) h4).trans ?_
  simp only [hF, jetFactor, h3, Nat.cast_sub hij]
  rw [monomialTerm]
  simp only [exponents]
  ring

/-- The source of a level series is the operator applied to the formal solution. -/
theorem apply_valueSource (hc : c.IsBounded T) (hΦ : ∀ n < 0, ∀ ψ, Φ n ψ = 0)
    (hstart : ∀ n ψ, StartsAt (-2 * n) (Φ n ψ))
    (hF : ∀ (j : ℕ) δ k a (ψ : Module.Dual ℂ expDecaying), ψ (F j δ k a) =
      regroup (fun n => Φ n ψ) j δ k a) {j : ℕ} {δ : Fin d →₀ ℕ} (hδ : ∑ l, δ l ≤ J) {n k : ℤ}
    (hj : (j : ℤ) = 2 * n + k) (hN : n ≤ N) (a : ℕ) (ψ : Module.Dual ℂ expDecaying) :
    ψ (valueSource (fun Q => mulMap Q) (c.toOperator J) t₀ F j δ k a) =
      ((coeff δ (c.act T t₀ N Φ n ψ)).coeff k).coeff a := by
  classical
  let Z := T ×ˢ Finset.range (N + 1) ×ˢ Finset.Icc (-N : ℤ) N ×ˢ
    Finset.HasAntidiagonal.antidiagonal δ
  rw [coeff_act hc hstart hj, valueSource, map_sum,
    Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij := (Finset.mem_Icc.1 hi).2
  rw [finsum_eq_sum_of_support_subset (s := Z.image (exponents i)), Finset.sum_image, map_sum]
  · refine Finset.sum_congr rfl fun z hz => ?_
    have h1 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hz).2).2).2
    exact apply_termMap hF hij hδ k a ψ (Finset.HasAntidiagonal.mem_antidiagonal.1 h1)
  · rintro ⟨⟨q, ν⟩, g, r, x⟩ hz ⟨⟨q', ν'⟩, g', r', x'⟩ hz' h
    have h1 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hz).2).2).2
    have h2 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hz').2).2).2
    obtain ⟨h3, h4, h5, h6, h7⟩ := OperatorExponents.mk.inj h
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
    have h8 : x.2 = x'.2 := add_left_cancel (h1.trans (h2.symm.trans (by rw [h4])))
    have h9 : x = x' := Prod.ext h4 h8
    have h10 : g = g' := by omega
    rw [h3, h6, h7, h9, h10]
  · intro x hx
    have h1 : x.jetPower ≤ δ := by_contra fun h => hx (by
      beta_reduce
      rw [termMap_eq_zero h, smul_zero])
    have h2 : c.toOperator J i x ≠ 0 := fun h => hx (by
      beta_reduce
      rw [h, termMap_apply h1, map_zero, LinearMap.zero_apply, smul_zero, smul_zero])
    rw [toOperator] at h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := ite_ne_right_iff.1 h2
    have h6 : c x.sOrder x.jetOrder (((i : ℤ) - x.sPower) / 2 + x.sOrder).toNat x.tPower ≠ 0 :=
      fun h => h5 (by rw [h]; rfl)
    have h7 := hc.tPower _ _ _ _ h6
    have h8 : (x.sOrder, x.jetOrder) ∈ T := by_contra fun h => h6 (by rw [hc.support _ _ h]; rfl)
    have h9 := abs_nonneg x.tPower
    have h10 := Int.two_mul_ediv_two_of_even h4
    have h11 : exponents i ((x.sOrder, x.jetOrder),
        (((i : ℤ) - x.sPower) / 2 + x.sOrder).toNat, x.tPower, x.jetPower, δ - x.jetPower) = x := by
      rw [exponents]
      congr 1
      dsimp only
      omega
    have h12 : (((i : ℤ) - x.sPower) / 2 + x.sOrder).toNat ≤ N := by
      by_contra h
      refine hx ?_
      beta_reduce
      have h12 : (seriesD ^ x.sOrder) (F (j - i) (δ - x.jetPower + x.jetOrder)) (k - x.sPower) a =
          0 := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ' => by
        have h13 : ((j - i : ℕ) : ℤ) = 2 * (n - (((i : ℤ) - x.sPower) / 2 + x.sOrder).toNat) +
            (k - x.sPower) + 2 * x.sOrder := by omega
        rw [map_seriesD]
        simp only [hF]
        have h14 := coeff_iterate_rootDeriv (fun n => Φ n ψ')
          (n - (((i : ℤ) - x.sPower) / 2 + x.sOrder).toNat) (δ - x.jetPower + x.jetOrder)
          x.sOrder (k - x.sPower) a
        rw [← h13, hΦ _ (by omega), Function.iterate_fixed (map_zero _)] at h14
        exact h14.symm
      rw [termMap_apply h1, h12, map_zero, smul_zero, smul_zero]
    have h13 := abs_lt.1 h7
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, ?_, h11⟩)
    refine Finset.mem_product.2 ⟨h8, Finset.mem_product.2
      ⟨Finset.mem_range.2 (by dsimp only; omega), Finset.mem_product.2
        ⟨Finset.mem_Icc.2 (by dsimp only; omega),
        Finset.HasAntidiagonal.mem_antidiagonal.2 (add_tsub_cancel_of_le h1)⟩⟩⟩

theorem valueSource_eq_zero (hF : ∀ (j : ℕ) δ k a (ψ : Module.Dual ℂ expDecaying), ψ (F j δ k a) =
      regroup (fun n => Φ n ψ) j δ k a) {j : ℕ} {δ : Fin d →₀ ℕ} {k : ℤ}
    (hj : ¬ Even ((j : ℤ) - k)) (a : ℕ) :
    valueSource (fun Q => mulMap Q) (c.toOperator J) t₀ F j δ k a = 0 := by
  refine Finset.sum_eq_zero fun i hi => finsum_eq_zero_of_forall_eq_zero fun x => ?_
  by_cases h1 : x.jetPower ≤ δ
  · by_cases h2 : ∑ l, x.jetPower l ≤ J ∧ Even ((i : ℤ) - x.sPower)
    · have h3 : (seriesD ^ x.sOrder) (F (j - i) (δ - x.jetPower + x.jetOrder)) (k - x.sPower) a =
          0 := by
        have h4 := seriesD_pow_mem (f := F (j - i) (δ - x.jetPower + x.jetOrder))
          (Z := fun k _ => if Even (((j - i : ℕ) : ℤ) - k) then ⊤ else ⊥)
          (fun k a => by
            have h5 : Even (((j - i : ℕ) : ℤ) - (k + 2)) ↔ Even (((j - i : ℕ) : ℤ) - k) := by
              rw [← sub_sub, Int.even_sub]
              simp
            simp [h5]) (fun k a => by
            split_ifs with h5
            · exact Submodule.mem_top
            · refine (Submodule.mem_bot _).2 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1
                fun ψ => ?_)
              rw [hF, regroup, ite_eq_right h5]) x.sOrder (k - x.sPower) a
        have h5 : ¬ Even (((j - i : ℕ) : ℤ) - (k - x.sPower)) := fun h => hj (by
          have h6 := h.add h2.2
          rw [Nat.cast_sub (Finset.mem_Icc.1 hi).2] at h6
          convert h6 using 1
          ring)
        rw [ite_eq_right h5] at h4
        exact (Submodule.mem_bot _).1 h4
      rw [termMap_apply h1, h3, map_zero, smul_zero, smul_zero]
    · rw [toOperator, ite_eq_right h2, termMap_apply h1]
      beta_reduce
      rw [map_zero, LinearMap.zero_apply, smul_zero, smul_zero]
  · rw [termMap_eq_zero h1, smul_zero]

/-- The equations near the root in the new order. -/
theorem isValueSolution (hc : c.IsBounded T) {P S : expDecaying →ₗ[ℂ] expDecaying}
    (hΦ : ∀ n < 0, ∀ ψ, Φ n ψ = 0) (hstart : ∀ n ψ, StartsAt (-2 * n) (Φ n ψ))
    (hF : ∀ (j : ℕ) δ k a (ψ : Module.Dual ℂ expDecaying), ψ (F j δ k a) =
      regroup (fun n => Φ n ψ) j δ k a)
    (hlog : ∀ j δ k, ∃ A : ℕ, ∀ a ≥ A, F j δ k a = 0)
    (heq : ∀ (n : ℤ) (N : ℕ), n ≤ N → 2 ≤ N → ∀ ψ, Φ n ψ - Φ n (ψ ∘ₗ P) +
      (coeffMap Rays.rootDeriv (Φ (n - 1) (ψ ∘ₗ (P + S))) +
        c.act T t₀ N Φ n (ψ ∘ₗ (P + S))) = 0) :
    IsValueSolution P S mulPolynomial (c.toOperator J) t₀ J F := by
  refine ⟨fun j δ hJ k a => ?_, fun j δ _ => ⟨j, fun k hk a => ?_⟩, fun j δ _ => hlog j δ⟩
  · refine eq_neg_of_add_eq_zero_left ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_)
    have h1 : ψ (firstOperator P S (F j δ) k a +
        (P (valueSource mulPolynomial (c.toOperator J) t₀ F j δ k a) +
          S (valueSource mulPolynomial (c.toOperator J) t₀ F j δ k a))) =
        ψ (F j δ k a) - (ψ ∘ₗ P) (F j δ k a) + ((ψ ∘ₗ (P + S)) (seriesDeriv 0 (F j δ) k a) +
          (ψ ∘ₗ (P + S)) (valueSource (fun Q => mulMap Q) (c.toOperator J) t₀ F j δ k a)) := by
      simp only [firstOperator, map_add, map_sub, LinearMap.comp_apply, LinearMap.add_apply]
      change _ = _ - _ + (_ + (ψ (P (valueSource mulPolynomial _ _ _ _ _ _ _)) +
        ψ (S (valueSource mulPolynomial _ _ _ _ _ _ _))))
      ring
    have h2 : ∀ ψ : Module.Dual ℂ expDecaying, ψ (seriesDeriv 0 (F j δ) k a) =
        (seriesD ^ 1) (regroup (fun n => Φ n ψ) j δ) k a := fun ψ => by
      refine (map_seriesD ψ 1 (F j δ) k a).trans ?_
      simp only [hF]
    rw [h1, h2, hF, hF]
    by_cases h3 : Even ((j : ℤ) - k)
    · obtain ⟨n, hn⟩ := h3
      have h4 : (j : ℤ) = 2 * n + k := by omega
      have h5 : (j : ℤ) = 2 * (n - 1) + k + 2 * (1 : ℕ) := by push_cast; omega
      have h6 := coeff_iterate_rootDeriv (fun n => Φ n (ψ ∘ₗ (P + S))) (n - 1) δ 1 k a
      rw [← h5] at h6
      have hN : n ≤ (n.toNat + 2 : ℕ) := by have := Int.self_le_toNat n; omega
      rw [apply_valueSource hc hΦ hstart hF (by omega) h4 hN,
        regroup_eq _ h4, regroup_eq _ h4, ← h6]
      have h7 := congrArg (fun f => ((coeff δ f).coeff k).coeff a) (heq n _ hN (by omega) ψ)
      beta_reduce at h7
      rw [map_add, map_sub, map_add] at h7
      exact h7
    · have h4 : ¬ Even ((j : ℤ) - (k + 2)) := fun h => h3 (by
        convert h.add even_two using 1
        ring)
      rw [valueSource_eq_zero hF h3, map_zero, pow_one]
      change _ - _ + (seriesDeriv 0 _ k a + 0) = _
      rw [seriesDeriv_zero_apply]
      simp only [regroup, ite_eq_right h3, ite_eq_right h4, smul_zero, add_zero, sub_zero]
  · refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_
    rw [hF, regroup]
    split_ifs with h
    · rw [hΦ _ (by omega)]
      rfl
    · rfl

end LevelForm

end MolecularGround
