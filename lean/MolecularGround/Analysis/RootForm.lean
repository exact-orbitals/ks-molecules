module

public import MolecularGround.Analysis.RootOrder

/-!
# The operators at a root as sums of single derivatives

The operators of a `RayOperator` are written as a `LevelForm` (`RayOperator.rootForm`). The second
derivatives in space give at most two derivatives in the coordinates of the rays. The coefficient of
`∂²/∂w²` is the square of the gradient of `w`, which vanishes at the root.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {d : ℕ}

/-! ### The derivatives in the coordinates of the rays -/

/-- The derivative in `w`, for `none`, or in one of the coordinates `η`. -/
def rayDeriv {A : Type*} [CommRing A] (D : A →+ A) :
    Option (Fin d) → MvPowerSeries (Fin d) A →+ MvPowerSeries (Fin d) A
  | none => coeffMap D
  | some l => (pderiv l : Derivation A _ _).toLinearMap.toAddMonoidHom

/-- The orders of the derivative in `w` and in `η`. -/
def raySymbol : Option (Fin d) → ℕ × (Fin d →₀ ℕ)
  | none => (1, 0)
  | some l => (0, Finsupp.single l 1)

theorem jetDeriv_zero {A : Type*} [CommRing A] (F : MvPowerSeries (Fin d) A) :
    jetDeriv 0 F = F := by
  ext κ
  rw [coeff_jetDeriv]
  simp

theorem jetDeriv_single_add {A : Type*} [CommRing A] (l : Fin d) (ν : Fin d →₀ ℕ)
    (F : MvPowerSeries (Fin d) A) :
    jetDeriv (Finsupp.single l 1 + ν) F = pderiv l (jetDeriv ν F) := by
  ext κ
  rw [coeff_jetDeriv, coeff_pderiv, mul_natCast_add_one, coeff_jetDeriv, smul_smul, ← add_assoc]
  congr 1
  rw [Fintype.prod_eq_mul_prod_compl l, Fintype.prod_eq_mul_prod_compl l, ← mul_assoc]
  congr 1
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [add_comm 1 (ν l), Nat.descFactorial_succ, Nat.add_sub_cancel]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h : i ≠ l := by simpa using hi
    simp [Finsupp.single_eq_of_ne h]

theorem jetDeriv_iterate {A : Type*} [CommRing A] (D : A →+ A) (F : MvPowerSeries (Fin d) A)
    (u : Option (Fin d)) : jetDeriv (raySymbol u).2 ((coeffMap D)^[(raySymbol u).1] F) =
      rayDeriv D u F := by
  cases u with
  | none => exact jetDeriv_zero _
  | some l =>
    have h := jetDeriv_single_add l 0 F
    rw [add_zero, jetDeriv_zero] at h
    exact h

theorem jetDeriv_iterate₂ {A : Type*} [CommRing A] (D : A →+ A) (F : MvPowerSeries (Fin d) A)
    (u v : Option (Fin d)) : jetDeriv (raySymbol u + raySymbol v).2
      ((coeffMap D)^[(raySymbol u + raySymbol v).1] F) = rayDeriv D u (rayDeriv D v F) := by
  have h1 : ∀ (l : Fin d) (G : MvPowerSeries (Fin d) A),
      jetDeriv (Finsupp.single l 1) G = pderiv l G := fun l G => by
    rw [← add_zero (Finsupp.single l 1), jetDeriv_single_add, jetDeriv_zero]
  cases u with
  | none =>
    cases v with
    | none =>
      change jetDeriv (0 + 0) _ = _
      rw [add_zero, jetDeriv_zero]
      rfl
    | some l =>
      change jetDeriv (0 + Finsupp.single l 1) (coeffMap D F) = coeffMap D (pderiv l F)
      rw [zero_add, h1, pderiv_coeffMap]
  | some l =>
    cases v with
    | none =>
      change jetDeriv (Finsupp.single l 1 + 0) (coeffMap D F) = pderiv l (coeffMap D F)
      rw [add_zero, h1]
    | some m =>
      change jetDeriv (Finsupp.single l 1 + Finsupp.single m 1) F = pderiv l (pderiv m F)
      rw [jetDeriv_single_add, h1]

/-- The derivative in `w` of the coefficients. -/
def baseDeriv : ℂ⸨X⸩ →+ ℂ⸨X⸩ :=
  (shiftDeriv (0 : Derivation ℂ ℂ ℂ) (1 / 2) (-2)).toAddMonoidHom

theorem rayDeriv_mul (u : Option (Fin d)) (f : MvPowerSeries (Fin d) ℂ⸨X⸩)
    (F : MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩) :
    rayDeriv Rays.rootDeriv u (map polyMap f * F) =
      map polyMap (rayDeriv baseDeriv u f) * F + map polyMap f * rayDeriv Rays.rootDeriv u F := by
  classical
  cases u with
  | none =>
    ext κ : 1
    simp only [rayDeriv, coeff_coeffMap, map_add, coeff_mul, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      rw [coeff_map, coeff_map]
      exact shiftDeriv_polyMap_mul (1 / 2) (-2) _ _
  | some l =>
    change pderiv l (map polyMap f * F) = map polyMap (pderiv l f) * F + _ * pderiv l F
    rw [Derivation.leibniz, pderiv_map, smul_eq_mul, smul_eq_mul]
    ring

namespace RayOperator

variable (O : RayOperator (Fin d) ℂ⸨X⸩)

/-- The coefficients of the derivative in space. -/
def spaceCoeff (a : Fin d) : Option (Fin d) → MvPowerSeries (Fin d) ℂ⸨X⸩
  | none => O.normal a
  | some l => O.gradient a l

theorem space_eq (a : Fin d) (F : MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩) :
    O.space polyMap Rays.rootDeriv a F =
      ∑ u, map polyMap (O.spaceCoeff a u) * rayDeriv Rays.rootDeriv u F := by
  rw [Fintype.sum_option, add_comm]
  rfl

/-- The coefficients of the second derivatives. -/
def secondCoeff (s : Option (Fin d) × Option (Fin d)) : MvPowerSeries (Fin d) ℂ⸨X⸩ :=
  ∑ a, O.spaceCoeff a s.1 * O.spaceCoeff a s.2

/-- The coefficients of the first derivatives. -/
def gradCoeff (v : Option (Fin d)) : MvPowerSeries (Fin d) ℂ⸨X⸩ :=
  ∑ a, ∑ u, O.spaceCoeff a u * rayDeriv baseDeriv u (O.spaceCoeff a v)

theorem sum_space_space (F : MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩) :
    ∑ a, O.space polyMap Rays.rootDeriv a (O.space polyMap Rays.rootDeriv a F) =
      ∑ s, map polyMap (O.secondCoeff s) *
        jetDeriv (raySymbol s.1 + raySymbol s.2).2
          ((coeffMap Rays.rootDeriv)^[(raySymbol s.1 + raySymbol s.2).1] F) +
      ∑ v, map polyMap (O.gradCoeff v) *
        jetDeriv (raySymbol v).2 ((coeffMap Rays.rootDeriv)^[(raySymbol v).1] F) := by
  simp only [jetDeriv_iterate, jetDeriv_iterate₂, space_eq, map_sum, rayDeriv_mul, secondCoeff,
    gradCoeff, map_mul, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib,
    Fintype.sum_prod_type]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  · rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    simp only [mul_assoc]

end RayOperator

/-! ### Level forms with one derivative -/

namespace LevelForm

/-- One derivative with the coefficients `K g r`. -/
def single (s : ℕ × (Fin d →₀ ℕ)) (K : ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)) :
    LevelForm d := fun q ν => if (q, ν) = s then K else 0

/-- The coefficients of a term of the order `g₀` that depends neither on `t` nor on `y`. -/
def constTerm (g₀ : ℕ) (f : MvPowerSeries (Fin d) ℂ⸨X⸩) (g : ℕ) (r : ℤ) :
    MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩) :=
  if g = g₀ ∧ r = 0 then MvPolynomial.C f else 0

variable {c c' : LevelForm d} {T : Finset (ℕ × (Fin d →₀ ℕ))} {t₀ : ℂ} {N : ℕ}
  {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩} {n : ℤ}
  {ψ : Module.Dual ℂ expDecaying}

theorem act_add : (c + c').act T t₀ N Φ n ψ = c.act T t₀ N Φ n ψ + c'.act T t₀ N Φ n ψ := by
  simp only [act, Pi.add_apply, map_add, polyAct_add, mul_add, Finset.sum_add_distrib]

theorem act_zero : (0 : LevelForm d).act T t₀ N Φ n ψ = 0 := by
  have h := act_add (c := 0) (c' := 0) (T := T) (t₀ := t₀) (N := N) (Φ := Φ) (n := n) (ψ := ψ)
  rwa [add_zero, left_eq_add] at h

theorem act_sum {α : Type*} (s : Finset α) (c : α → LevelForm d) :
    (∑ x ∈ s, c x).act T t₀ N Φ n ψ = ∑ x ∈ s, (c x).act T t₀ N Φ n ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, act_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, act_add, ih]

theorem act_single {s : ℕ × (Fin d →₀ ℕ)} (hs : s ∈ T)
    (K : ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)) :
    (single s K).act T t₀ N Φ n ψ = ∑ g ∈ Finset.range (N + 1), ∑ r ∈ Finset.Icc (-N : ℤ) N,
      C (polyMap (algebraMap ℂ _ (t₀ ^ r))) * polyAct mulMap ((K g r).map (map polyMap))
        (fun ψ => jetDeriv s.2 ((coeffMap Rays.rootDeriv)^[s.1] (Φ (n - g) ψ))) ψ := by
  rw [act, Finset.sum_eq_single s]
  · simp only [single, ite_true]
  · intro s' _ h
    have h1 : single s K s'.1 s'.2 = 0 := ite_eq_right h
    simp only [h1, Pi.zero_apply, map_zero]
    exact Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
      Finset.sum_empty
  · exact fun h => absurd hs h

theorem act_constTerm {s : ℕ × (Fin d →₀ ℕ)} (hs : s ∈ T) {g₀ : ℕ} (hN : g₀ ≤ N)
    (f : MvPowerSeries (Fin d) ℂ⸨X⸩) : (single s (constTerm g₀ f)).act T t₀ N Φ n ψ =
      map polyMap f * jetDeriv s.2 ((coeffMap Rays.rootDeriv)^[s.1] (Φ (n - g₀) ψ)) := by
  rw [act_single hs, Finset.sum_eq_single g₀, Finset.sum_eq_single 0]
  · rw [constTerm, ite_eq_left ⟨rfl, rfl⟩, zpow_zero, map_one, map_one, map_one, one_mul,
      MvPolynomial.map_C, polyAct_C]
  · intro r _ hr
    rw [constTerm, ite_eq_right fun h => hr h.2, map_zero]
    exact mul_eq_zero_of_right _ Finset.sum_empty
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h
  · intro g _ hg
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [constTerm, ite_eq_right fun h => hg h.1, map_zero]
    exact mul_eq_zero_of_right _ Finset.sum_empty
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem IsBounded.add (hc : c.IsBounded T) (hc' : c'.IsBounded T) : (c + c').IsBounded T := by
  have h1 : ∀ q ν g r m κ p, (coeff κ (((c + c') q ν g r).coeff m)).coeff p ≠ 0 →
      (coeff κ ((c q ν g r).coeff m)).coeff p ≠ 0 ∨ (coeff κ ((c' q ν g r).coeff m)).coeff p ≠ 0 :=
    fun q ν g r m κ p h => by
      by_contra! h'
      refine h (Eq.trans ?_ ((congrArg₂ (· + ·) h'.1 h'.2).trans (add_zero _)))
      rfl
  refine ⟨fun q ν h => ?_, fun q ν g r h => ?_, fun q ν g r m κ p h => ?_,
    fun q ν g r m κ p h => ?_⟩
  · change c q ν + c' q ν = 0
    rw [hc.support q ν h, hc'.support q ν h, add_zero]
  · by_cases h2 : c q ν g r = 0
    · refine hc'.tPower q ν g r fun h3 => h ?_
      change c q ν g r + c' q ν g r = 0
      rw [h2, h3, add_zero]
    · exact hc.tPower q ν g r h2
  · exact (h1 _ _ _ _ _ _ _ h).elim (hc.decay _ _ _ _ _ _ _) (hc'.decay _ _ _ _ _ _ _)
  · exact (h1 _ _ _ _ _ _ _ h).elim (hc.order _ _ _ _ _ _ _) (hc'.order _ _ _ _ _ _ _)

theorem IsBounded.zero : (0 : LevelForm d).IsBounded T :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ h => absurd rfl h,
    fun _ _ _ _ _ _ _ h => absurd rfl h⟩

theorem IsBounded.sum {α : Type*} {s : Finset α} {c : α → LevelForm d}
    (h : ∀ x ∈ s, (c x).IsBounded T) : (∑ x ∈ s, c x).IsBounded T :=
  Finset.sum_induction _ (fun c : LevelForm d => c.IsBounded T) (fun _ _ => IsBounded.add)
    IsBounded.zero h

theorem isBounded_single {s : ℕ × (Fin d →₀ ℕ)} (hs : s ∈ T)
    {K : ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)}
    (h1 : ∀ g r, K g r ≠ 0 → |r| < g)
    (h2 : ∀ g r m κ p, (coeff κ ((K g r).coeff m)).coeff p ≠ 0 →
      -(g : ℤ) ≤ r + p + 2 * (∑ l, κ l : ℕ))
    (h3 : ∀ g r m κ p, (coeff κ ((K g r).coeff m)).coeff p ≠ 0 →
      1 ≤ 2 * (g : ℤ) + p - 2 * s.1 ∧ ∑ l, s.2 l ≤ 2 * (g : ℤ) + p - 2 * s.1 ∧
        (2 * (g : ℤ) + p - 2 * s.1 = 1 → s.1 = 0 ∧ s.2 = 0)) :
    (single s K).IsBounded T := by
  have h4 : ∀ q ν, single s K q ν ≠ 0 → (q, ν) = s ∧ single s K q ν = K := fun q ν h => by
    rw [single] at h ⊢
    obtain ⟨h5, -⟩ := ite_ne_right_iff.1 h
    exact ⟨h5, ite_eq_left h5⟩
  refine ⟨fun q ν h => by_contra fun h' => h ((h4 q ν h').1 ▸ hs), fun q ν g r h => ?_,
    fun q ν g r m κ p h => ?_, fun q ν g r m κ p h => ?_⟩
  all_goals
    obtain ⟨rfl, h5⟩ := h4 q ν fun h' => h (by rw [h']; rfl)
    rw [h5] at h
  · exact h1 _ _ h
  · exact h2 _ _ _ _ _ h
  · exact h3 _ _ _ _ _ h

theorem isBounded_constTerm {s : ℕ × (Fin d →₀ ℕ)} (hs : s ∈ T) {g : ℕ} (hg : 1 ≤ g)
    {f : MvPowerSeries (Fin d) ℂ⸨X⸩} {m : ℤ} (hf : StartsAt m f) (h1 : -(g : ℤ) ≤ m)
    (h2 : 2 * s.1 + ((∑ l, s.2 l : ℕ) : ℤ) ≤ 2 * (g : ℤ) + m) (h3 : 2 * s.1 + 2 ≤ 2 * (g : ℤ) + m) :
    (single s (constTerm g f)).IsBounded T := by
  have h4 : ∀ g' r, constTerm g f g' r ≠ 0 → g' = g ∧ r = 0 ∧ constTerm g f g' r =
      MvPolynomial.C f := fun g' r h => by
    rw [constTerm] at h ⊢
    obtain ⟨h5, -⟩ := ite_ne_right_iff.1 h
    exact ⟨h5.1, h5.2, ite_eq_left h5⟩
  have h5 : ∀ g' r x κ p, (coeff κ ((constTerm g f g' r).coeff x)).coeff p ≠ 0 →
      g' = g ∧ r = 0 ∧ m ≤ p := fun g' r x κ p h => by
    obtain ⟨rfl, rfl, h6⟩ := h4 g' r fun h' => h (by rw [h']; rfl)
    refine ⟨rfl, rfl, not_lt.1 fun hp => h ?_⟩
    rw [h6, MvPolynomial.coeff_C]
    split_ifs
    · exact hf κ p hp
    · rfl
  refine isBounded_single hs (fun g' r h => ?_) (fun g' r x κ p h => ?_) fun g' r x κ p h => ?_
  · obtain ⟨rfl, rfl, -⟩ := h4 g' r h
    rw [abs_zero]
    omega
  · obtain ⟨rfl, rfl, h6⟩ := h5 g' r x κ p h
    omega
  · obtain ⟨rfl, rfl, h6⟩ := h5 g' r x κ p h
    refine ⟨by omega, by omega, by omega⟩

end LevelForm

/-! ### The operators of the tags -/

theorem polyAct_sum {A α : Type*} [CommRing A] (s : Finset α) (p : α → MvPolynomial (Fin 3) A)
    (Φ : Module.Dual ℂ expDecaying → A) (ψ : Module.Dual ℂ expDecaying) :
    polyAct mulMap (∑ x ∈ s, p x) Φ ψ = ∑ x ∈ s, polyAct mulMap (p x) Φ ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Finset.sum_empty
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, polyAct_add, ih]

namespace RayOperator

open LevelForm

variable (O : RayOperator (Fin d) ℂ⸨X⸩)
  (K : ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩))

/-- The derivatives that occur. -/
def rootSupport (d : ℕ) : Finset (ℕ × (Fin d →₀ ℕ)) :=
  insert 0 (Finset.univ.image raySymbol ∪
    Finset.univ.image fun s : Option (Fin d) × Option (Fin d) => raySymbol s.1 + raySymbol s.2)

theorem raySymbol_mem (v : Option (Fin d)) : raySymbol v ∈ rootSupport d :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ v)))

theorem raySymbol_add_mem (s : Option (Fin d) × Option (Fin d)) :
    raySymbol s.1 + raySymbol s.2 ∈ rootSupport d :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem
    (fun s : Option (Fin d) × Option (Fin d) => raySymbol s.1 + raySymbol s.2) (Finset.mem_univ s)))

/-- The operators as sums of single derivatives. Here `K` are the multipoles, sorted by the powers
of `t`. The term with one derivative in `w` and the order one is left out. -/
def rootForm : LevelForm d :=
  ∑ s : Option (Fin d) × Option (Fin d), LevelForm.single (raySymbol s.1 + raySymbol s.2)
      (LevelForm.constTerm 2 (C (algebraMap ℂ _ (-1 / 2)) * O.secondCoeff s)) +
    ∑ v, LevelForm.single (raySymbol v)
      (LevelForm.constTerm 2 (C (algebraMap ℂ _ (-1 / 2)) * O.gradCoeff v)) +
    LevelForm.single 0 (LevelForm.constTerm 1 O.halfDiv) + LevelForm.single 0 K

variable {O K} {t₀ : ℂ} {N : ℕ}
  {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩}

theorem source_eq_act (hN : 2 ≤ N) (hK₀ : ∀ r, K 0 r = 0) (hK : ∀ g ∈ Finset.Icc 1 N,
      O.potential g = ∑ r ∈ Finset.Icc (-N : ℤ) N,
        MvPolynomial.C (C (algebraMap ℂ _ (t₀ ^ r))) * K g r) (n : ℤ)
    (ψ : Module.Dual ℂ expDecaying) :
    O.source polyMap Rays.rootDeriv Φ N n ψ = coeffMap Rays.rootDeriv (Φ (n - 1) ψ) +
      (O.rootForm K).act (rootSupport d) t₀ N Φ n ψ := by
  have h1 : (0 : ℕ × (Fin d →₀ ℕ)) ∈ rootSupport d := Finset.mem_insert_self _ _
  have h4 : map polyMap (C (algebraMap ℂ ℂ⸨X⸩ (-1 / 2)) : MvPowerSeries (Fin d) ℂ⸨X⸩) =
      -C (polyMap (algebraMap ℂ ℂ⸨X⸩ (1 / 2))) := by
    rw [map_C, neg_div, map_neg, map_neg, map_neg]
  have h5 : (LevelForm.single 0 K).act (rootSupport d) t₀ N Φ n ψ = ∑ p ∈ Finset.Icc 1 N,
      polyAct mulMap ((O.potential p).map (map polyMap)) (Φ (n - p)) ψ := by
    rw [LevelForm.act_single h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h7 : ∀ m : ℤ, (fun ψ => jetDeriv (0 : ℕ × (Fin d →₀ ℕ)).2
        ((coeffMap Rays.rootDeriv)^[(0 : ℕ × (Fin d →₀ ℕ)).1] (Φ m ψ))) = Φ m := fun m =>
      funext fun ψ => jetDeriv_zero _
    simp only [h7, hK₀, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
      Finset.sum_empty) (Finset.sum_congr rfl fun g hg => ?_)).trans (zero_add _)
    have hg' : g ∈ Finset.Icc 1 N := Finset.mem_Icc.2 (by have := Finset.mem_Ico.1 hg; omega)
    rw [hK g hg', map_sum, polyAct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.map_C, polyAct_C_mul, map_C]
  rw [rootForm, LevelForm.act_add, LevelForm.act_add, LevelForm.act_add, LevelForm.act_sum,
    LevelForm.act_sum,
    Finset.sum_congr rfl fun s _ => LevelForm.act_constTerm (raySymbol_add_mem s) hN _,
    Finset.sum_congr rfl fun v _ => LevelForm.act_constTerm (raySymbol_mem v) hN _,
    LevelForm.act_constTerm h1 (by omega), h5, source, sum_space_space]
  simp only [map_mul, h4, mul_assoc, ← Finset.mul_sum]
  have h6 : jetDeriv (0 : ℕ × (Fin d →₀ ℕ)).2 ((coeffMap Rays.rootDeriv)^[(0 : ℕ × (Fin d →₀ ℕ)).1]
      (Φ (n - (1 : ℕ)) ψ)) = Φ (n - 1) ψ := jetDeriv_zero _
  rw [h6]
  push_cast
  ring

theorem startsAt_baseDeriv {m : ℤ} {f : MvPowerSeries (Fin d) ℂ⸨X⸩} (hf : StartsAt m f)
    (u : Option (Fin d)) : StartsAt (m - 2) (rayDeriv baseDeriv u f) := by
  cases u with
  | none =>
    intro κ k hk
    have h1 := coeff_shiftDeriv_zero (1 / 2) (-2) (coeff κ f) (k + 2)
    rw [add_neg_cancel_right, hf κ (k + 2) (by omega), mul_zero] at h1
    exact h1
  | some l => exact (hf.pderiv l).mono (by omega)

theorem startsAt_spaceCoeff (hO : O.IsDerivRegular) (a : Fin d) (u : Option (Fin d)) :
    StartsAt 0 (O.spaceCoeff a u) := by
  cases u with
  | none => exact hO.normal a
  | some l => exact hO.gradient a l

theorem startsAt_gradCoeff_none (hO : O.IsDerivRegular)
    (hn : StartsAt 2 (∑ a, O.normal a ^ 2)) : StartsAt 0 (O.gradCoeff none) := by
  have h1 : ∀ f : MvPowerSeries (Fin d) ℂ⸨X⸩, f * coeffMap baseDeriv f =
      C (algebraMap ℂ _ (1 / 2)) * coeffMap baseDeriv (f ^ 2) := fun f => by
    have h2 : coeffMap baseDeriv (f ^ 2) = f * coeffMap baseDeriv f + coeffMap baseDeriv f * f := by
      rw [pow_two]
      ext κ : 1
      simp only [coeff_coeffMap, map_add, coeff_mul, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => (shiftDeriv_mul _ _ _ _ _).trans (add_comm _ _)
    have h3 : (C (algebraMap ℂ ℂ⸨X⸩ (1 / 2)) : MvPowerSeries (Fin d) ℂ⸨X⸩) * 2 = 1 := by
      rw [← map_ofNat (C (σ := Fin d) (R := ℂ⸨X⸩)) 2, ← map_ofNat (algebraMap ℂ ℂ⸨X⸩) 2, ← map_mul,
        ← map_mul]
      norm_num
    rw [h2]
    linear_combination (-(f * coeffMap baseDeriv f)) * h3
  have h2 : O.gradCoeff none = C (algebraMap ℂ _ (1 / 2)) *
      rayDeriv baseDeriv none (∑ a, O.normal a ^ 2) +
        ∑ a, ∑ l, O.gradient a l * pderiv l (O.normal a) := by
    rw [gradCoeff, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_option]
    exact congrArg (· + _) (h1 (O.normal a))
  rw [h2]
  refine (((startsAt_C_algebraMap _).mul (startsAt_baseDeriv hn none)).mono (by omega)).add ?_
  exact StartsAt.sum fun a _ => StartsAt.sum fun l _ =>
    ((hO.gradient a l).mul ((hO.normal a).pderiv l)).mono (by omega)

/-- The coefficients begin at the powers of `w` that a level series allows. -/
theorem isBounded_rootForm (hO : O.IsDerivRegular) (hn : StartsAt 2 (∑ a, O.normal a ^ 2))
    (h1 : ∀ g r, K g r ≠ 0 → |r| < g)
    (h2 : ∀ g r m κ p, (coeff κ ((K g r).coeff m)).coeff p ≠ 0 →
      1 - 2 * (g : ℤ) ≤ p ∧ -(g : ℤ) ≤ r + p + 2 * (∑ l, κ l : ℕ)) :
    (O.rootForm K).IsBounded (rootSupport d) := by
  have h3 : ∀ {m f}, StartsAt m f →
      StartsAt m (C (algebraMap ℂ ℂ⸨X⸩ (-1 / 2)) * f : MvPowerSeries (Fin d) ℂ⸨X⸩) :=
    fun {m f} hf => ((startsAt_C_algebraMap _).mul hf).mono (by omega)
  have h4 : ∀ l : Fin d, ∑ i, (Finsupp.single l 1 : Fin d →₀ ℕ) i = 1 := fun l => by
    simp [Finsupp.single_apply]
  refine ((IsBounded.sum fun s _ => ?_).add (IsBounded.sum fun v _ => ?_)).add ?_ |>.add ?_
  · obtain ⟨u, v⟩ := s
    have h5 : StartsAt 0 (O.secondCoeff (u, v)) := StartsAt.sum fun a _ =>
      ((startsAt_spaceCoeff hO a u).mul (startsAt_spaceCoeff hO a v)).mono (by omega)
    cases u with
    | none =>
      cases v with
      | none =>
        have h6 : StartsAt 2 (O.secondCoeff (none, none)) := by
          simp only [pow_two] at hn
          exact hn
        exact isBounded_constTerm (raySymbol_add_mem _) one_le_two (h3 h6) (by omega)
          (by simp [raySymbol]) (by simp [raySymbol])
      | some m =>
        exact isBounded_constTerm (raySymbol_add_mem _) one_le_two (h3 h5) (by omega)
          (by simp [raySymbol, h4]) (by simp [raySymbol])
    | some l =>
      cases v with
      | none =>
        exact isBounded_constTerm (raySymbol_add_mem _) one_le_two (h3 h5) (by omega)
          (by simp [raySymbol, h4]) (by simp [raySymbol])
      | some m =>
        exact isBounded_constTerm (raySymbol_add_mem _) one_le_two (h3 h5) (by omega)
          (by simp [raySymbol, h4, Finset.sum_add_distrib]) (by simp [raySymbol])
  · cases v with
    | none =>
      exact isBounded_constTerm (raySymbol_mem _) (by omega) (h3 (startsAt_gradCoeff_none hO hn))
        (by omega) (by simp [raySymbol]) (by simp [raySymbol])
    | some l =>
      have h5 : StartsAt (-2) (O.gradCoeff (some l)) := StartsAt.sum fun a _ =>
        StartsAt.sum fun u _ => ((startsAt_spaceCoeff hO a u).mul
          (startsAt_baseDeriv (hO.gradient a l) u)).mono (by omega)
      exact isBounded_constTerm (raySymbol_mem _) (by omega) (h3 h5) (by omega)
        (by simp [raySymbol, h4]) (by simp [raySymbol])
  · exact isBounded_constTerm (Finset.mem_insert_self _ _) le_rfl hO.halfDiv (by omega) (by simp)
      (by simp)
  · refine isBounded_single (Finset.mem_insert_self _ _) h1 (fun g r m κ p h => (h2 g r m κ p h).2)
      fun g r m κ p h => ?_
    have h5 := (h2 g r m κ p h).1
    simp only [Prod.fst_zero, Prod.snd_zero, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero]
    push_cast
    exact ⟨by omega, by omega, fun _ => ⟨trivial, trivial⟩⟩

end RayOperator

end MolecularGround
