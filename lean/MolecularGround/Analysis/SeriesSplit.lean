module

public import MolecularGround.Analysis.DirectionSeries
public import MolecularGround.Analysis.FirstExponent
public import MolecularGround.Analysis.LogSeries

/-!
# Series in `η` with Laurent series in `ε` as coefficients

A series in `ε` and `η` is a series in `η` whose coefficients are series in `ε` (`splitHom`).
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι S S' : Type*} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']

/-! ### Laurent series -/

omit [Algebra ℂ S] [Algebra ℂ S'] in
/-- A homomorphism of the coefficients of Laurent series. -/
def laurentMap (φ : S →+* S') : S⸨X⸩ →+* S'⸨X⸩ where
  toFun f := f.map φ
  map_zero' := by ext; simp
  map_one' := by
    ext k
    rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs
    exacts [map_one φ, map_zero φ]
  map_add' f g := by ext; simp
  map_mul' f g := by
    ext k
    have h : ∀ f : S⸨X⸩, (f.map φ).support ⊆ f.support := fun f k hk hf => hk (by
      rw [HahnSeries.map_coeff, hf, map_zero])
    rw [HahnSeries.map_coeff, HahnSeries.coeff_mul, map_sum, HahnSeries.coeff_mul]
    refine (Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm.trans
      (Finset.sum_congr rfl fun x _ => map_mul φ _ _)
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hx
      exact Finset.mem_antidiagonal.2 ⟨h f h1, h g h2, h3⟩
    · rw [map_mul]
      by_contra h1
      exact hx' (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1,
        (Finset.mem_antidiagonal.1 hx).2.2⟩)

omit [Algebra ℂ S] [Algebra ℂ S'] in
theorem coeff_laurentMap (φ : S →+* S') (f : S⸨X⸩) (k : ℤ) :
    (laurentMap φ f).coeff k = φ (f.coeff k) := rfl

variable [Fintype ι]

/-! ### The variable `ε` alone -/

/-- The value at `η = 0`, a power series in `ε`. -/
def powerPart : MvPowerSeries (Option ι) S →+* PowerSeries S :=
  substHom (σ := Unit) fun a => a.elim (X ()) 0

/-- The value at `η = 0`, a Laurent series in `ε`. -/
def atOrigin : MvPowerSeries (Option ι) S →+* S⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ S).comp powerPart

theorem coeff_atOrigin (f : MvPowerSeries (Option ι) S) (k : ℤ) :
    (atOrigin f).coeff k = if k < 0 then 0 else PowerSeries.coeff k.natAbs (powerPart f) :=
  PowerSeries.coeff_coe _ _

theorem coeff_atOrigin_zero (f : MvPowerSeries (Option ι) S) :
    (atOrigin f).coeff 0 = constantCoeff f := by
  rw [coeff_atOrigin, ite_eq_right (lt_irrefl _)]
  exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_substHom _ _)

theorem powerPart_X : powerPart (X none : MvPowerSeries (Option ι) S) = PowerSeries.X :=
  substHom_X (ξ := fun a : Option ι => a.elim (X ()) 0) (a := none) (constantCoeff_X _)

theorem atOrigin_X : atOrigin (X none : MvPowerSeries (Option ι) S) = HahnSeries.single 1 1 := by
  rw [atOrigin, RingHom.comp_apply, powerPart_X, HahnSeries.ofPowerSeries_X]

omit [Fintype ι] in
theorem mapCoeff_X (δ : Derivation ℂ S S) (a : ι) :
    mapCoeff δ.toLinearMap (X a : MvPowerSeries ι S) = 0 := by
  classical
  ext κ
  rw [coeff_mapCoeff, coeff_X, map_zero]
  split_ifs
  exacts [δ.map_one_eq_zero, map_zero _]

theorem coeff_X_mul_pderiv (p : MvPowerSeries Unit S) (n : ℕ) :
    PowerSeries.coeff n (X () * pderiv () p : MvPowerSeries Unit S) =
      (n : ℂ) • PowerSeries.coeff n p := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_smul]
    exact (congrArg (fun κ => coeff κ (X () * pderiv () p)) (Finsupp.single_zero ())).trans
      (coeff_zero_X_mul _ _)
  · have h : (Finsupp.single () (n + 1) : Unit →₀ ℕ) =
        Finsupp.single () 1 + Finsupp.single () n := by
      rw [← Finsupp.single_add, add_comm]
    change coeff (Finsupp.single () (n + 1)) (X () * pderiv () p) =
      _ • coeff (Finsupp.single () (n + 1)) p
    rw [h, X, coeff_add_monomial_mul, one_mul, coeff_pderiv', add_comm (Finsupp.single () 1),
      Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]

theorem powerPart_pderiv (f : MvPowerSeries (Option ι) S) :
    powerPart (pderiv none f) = pderiv () (powerPart f : MvPowerSeries Unit S) := by
  refine ((pderiv_substHom _ () f).trans ?_).symm
  rw [Fintype.sum_option]
  simp [pderiv_X_self]
  rfl

theorem powerPart_constHom (f : MvPowerSeries ι S) :
    powerPart (constHom f) = PowerSeries.C (constantCoeff f) := by
  refine eq_of_pderiv_eq (σ := Unit) (fun l => ?_) ?_
  · refine (powerPart_pderiv _).symm.trans ?_
    rw [pderiv_none_constHom, map_zero]
    exact pderiv_C.symm
  · exact (constantCoeff_substHom _ _).trans ((constantCoeff_substHom _ _).trans
      (constantCoeff_C _).symm)

theorem eulerMap_atOrigin (δ : Derivation ℂ S S) (c : ℂ) (f : MvPowerSeries (Option ι) S) :
    eulerMap δ c (atOrigin f) =
      atOrigin (mapCoeff δ.toLinearMap f + C (algebraMap ℂ S c) * (X none * pderiv none f)) := by
  have h1 : powerPart (mapCoeff δ.toLinearMap f + C (algebraMap ℂ S c) * (X none * pderiv none f)) =
      (mapCoeff δ.toLinearMap (powerPart f : MvPowerSeries Unit S) +
        C (algebraMap ℂ S c) * (X () * pderiv () (powerPart f : MvPowerSeries Unit S)) :
          MvPowerSeries Unit S) := by
    have h2 : ∀ a : Option ι, mapCoeff δ.toLinearMap
        (a.elim (X ()) 0 : MvPowerSeries Unit S) = 0 := fun a => by
      rcases a with _ | a
      · exact mapCoeff_X δ ()
      · exact map_zero _
    rw [map_add, map_mul, map_mul, powerPart_pderiv, powerPart_X]
    exact congrArg₂ (· + ·) (mapCoeff_substHom δ h2 f).symm (congrArg (· * _) (substHom_C _))
  ext k
  rw [coeff_eulerMap, coeff_atOrigin, coeff_atOrigin, h1]
  split_ifs with hk
  · rw [smul_zero, map_zero, add_zero]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
    rw [Int.natAbs_natCast, map_add (PowerSeries.coeff n)]
    refine (add_comm _ _).trans (congrArg (δ _ + ·) ?_)
    refine Eq.trans ?_ (coeff_C_mul (Finsupp.single () n) _ _).symm
    refine Eq.trans ?_ (congrArg (algebraMap ℂ S c * ·) (coeff_X_mul_pderiv _ n)).symm
    rw [mul_smul, Int.cast_natCast, ← Algebra.smul_def]

/-! ### All variables -/

/-- A series in `ε` and `η` as a series in `η`. -/
def splitHom : MvPowerSeries (Option ι) S →+* MvPowerSeries ι S⸨X⸩ :=
  taylorHom (D := fun l => (pderiv (some l) : Derivation S _ _).toLinearMap.toAddMonoidHom)
    (fun l l' => AddMonoidHom.ext fun f => pderiv_comm (some l) (some l') f) atOrigin
    (fun l f g => ((pderiv (some l)).leibniz f g).trans (by
      rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]; rfl))

theorem constantCoeff_splitHom (f : MvPowerSeries (Option ι) S) :
    constantCoeff (splitHom f) = atOrigin f := constantCoeff_taylorHom _

theorem pderiv_splitHom (l : ι) (f : MvPowerSeries (Option ι) S) :
    pderiv l (splitHom f) = splitHom (pderiv (some l) f) := pderiv_taylorHom _ _

theorem splitHom_X : splitHom (X none : MvPowerSeries (Option ι) S) =
    C (HahnSeries.single 1 1) := by
  refine eq_of_pderiv_eq (fun l => ?_) ?_
  · rw [pderiv_splitHom, pderiv_X_of_ne (Option.some_ne_none l).symm, map_zero, pderiv_C]
  · rw [constantCoeff_splitHom, atOrigin_X, constantCoeff_C]

theorem splitHom_C (c : S) :
    splitHom (C c : MvPowerSeries (Option ι) S) = C (HahnSeries.C c) := by
  refine eq_of_pderiv_eq (fun l => ?_) ?_
  · rw [pderiv_splitHom, pderiv_C, map_zero, pderiv_C]
  · rw [constantCoeff_splitHom, constantCoeff_C, atOrigin, RingHom.comp_apply, powerPart,
      substHom_C]
    exact HahnSeries.ofPowerSeries_C c

theorem splitHom_constHom (f : MvPowerSeries ι S) :
    splitHom (constHom f) = map HahnSeries.C f := by
  classical
  refine sub_eq_zero.1 (eq_zero_of_chain (ι := ι) (D := fun a => pderiv a)
    (c := fun l a => if a = l then 1 else 0) (u := fun f => splitHom (constHom f) -
      map HahnSeries.C f) (fun f => ?_) (fun l f => ?_) f)
  · rw [map_sub, constantCoeff_splitHom, atOrigin, RingHom.comp_apply, powerPart_constHom,
      HahnSeries.ofPowerSeries_C, constantCoeff_map, sub_self]
  · simp only [map_sub, pderiv_splitHom, pderiv_some_constHom, pderiv_map, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem coeffMap_eulerMap_splitHom (δ : Derivation ℂ S S) (c : ℂ)
    (f : MvPowerSeries (Option ι) S) : coeffMap (eulerMap δ c).toAddMonoidHom (splitHom f) =
      splitHom (mapCoeff δ.toLinearMap f + C (algebraMap ℂ S c) * (X none * pderiv none f)) := by
  classical
  refine sub_eq_zero.1 (eq_zero_of_chain (ι := ι) (D := fun a => pderiv (some a))
    (c := fun l a => if a = l then 1 else 0) (u := fun f => coeffMap (eulerMap δ c).toAddMonoidHom
      (splitHom f) - splitHom (mapCoeff δ.toLinearMap f +
        C (algebraMap ℂ S c) * (X none * pderiv none f)))
    (fun f => ?_) (fun l f => ?_) f)
  · rw [map_sub, constantCoeff_splitHom, ← eulerMap_atOrigin, ← constantCoeff_splitHom]
    exact sub_self _
  · have h1 : pderiv (some l) (mapCoeff δ.toLinearMap f +
        C (algebraMap ℂ S c) * (X none * pderiv none f)) =
        mapCoeff δ.toLinearMap (pderiv (some l) f) +
          C (algebraMap ℂ S c) * (X none * pderiv none (pderiv (some l) f)) := by
      rw [map_add, pderiv_mapCoeff, Derivation.leibniz, Derivation.leibniz, pderiv_C,
        pderiv_X_of_ne (Option.some_ne_none l).symm, pderiv_comm]
      simp only [mul_zero, add_zero, smul_eq_mul]
    simp only [map_sub, pderiv_coeffMap, pderiv_splitHom, h1, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem map_laurentMap_splitHom (φ : S →+* S') (f : MvPowerSeries (Option ι) S) :
    map (laurentMap φ) (splitHom f) = splitHom (map φ f) := by
  classical
  refine sub_eq_zero.1 (eq_zero_of_chain (ι := ι) (D := fun a => pderiv (some a))
    (c := fun l a => if a = l then 1 else 0)
    (u := fun f => map (laurentMap φ) (splitHom f) - splitHom (map φ f))
    (fun f => ?_) (fun l f => ?_) f)
  · have h : powerPart (map φ f) = PowerSeries.map φ (powerPart f) := by
      refine Eq.trans ?_ (map_substHom φ _ f).symm
      rw [powerPart]
      congr 2
      funext a
      rcases a with _ | a
      exacts [(map_X _ _).symm, (map_zero _).symm]
    rw [map_sub, constantCoeff_map, constantCoeff_splitHom, constantCoeff_splitHom, sub_eq_zero]
    ext k
    rw [coeff_laurentMap, coeff_atOrigin, coeff_atOrigin, h, PowerSeries.coeff_map]
    split_ifs
    exacts [map_zero φ, rfl]
  · simp only [map_sub, pderiv_map, pderiv_splitHom, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem coeff_add_single_splitHom (f : MvPowerSeries (Option ι) S) (κ : ι →₀ ℕ) (l : ι) (k : ℤ) :
    (coeff (κ + Finsupp.single l 1) (splitHom f)).coeff k =
      ((κ l : ℂ) + 1)⁻¹ • (coeff κ (splitHom (pderiv (some l) f))).coeff k := by
  have h : (κ l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (κ l)
  rw [← pderiv_splitHom, coeff_pderiv, mul_natCast_add_one, HahnSeries.coeff_nsmul, Pi.smul_apply,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one, inv_smul_smul₀ h]

theorem startsAt_splitHom (f : MvPowerSeries (Option ι) S) : StartsAt 0 (splitHom f) :=
  fun κ k hk => by
    induction κ using degree_induction generalizing f with
    | h0 =>
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_splitHom, coeff_atOrigin,
        ite_eq_left hk]
    | h κ l ih =>
      rw [coeff_add_single_splitHom, ih κ le_rfl, smul_zero]

end MolecularGround
