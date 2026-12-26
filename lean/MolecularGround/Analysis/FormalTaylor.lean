module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic

/-!
# Formal Taylor series

Let `D l` be commuting derivations of a ring `R` and `ε` a homomorphism of `R` to a ring `S`. The
series `∑ ε(D^κ f)/κ! η^κ` depends on `f` by a ring homomorphism, and it turns `D l` into `∂/∂η_l`
(`taylorHom`). Taylor series of smooth functions are of this kind, and so is a shift of the variable
of a series by a series in other variables.
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {σ R S S' : Type*}

/-! ### Series and their derivatives -/

theorem exists_eq_add_single {κ : σ →₀ ℕ} {n : ℕ} (hκ : κ.degree = n + 1) :
    ∃ l κ', κ = κ' + Finsupp.single l 1 ∧ κ'.degree = n := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, κ l ≠ 0 := by
    by_contra h
    push Not at h
    rw [show κ = 0 from Finsupp.ext h, map_zero] at hκ
    omega
  have h1 : κ - Finsupp.single l 1 + Finsupp.single l 1 = κ :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hl))
  refine ⟨l, _, h1.symm, ?_⟩
  have h3 := congrArg Finsupp.degree h1
  rw [map_add, Finsupp.degree_single, hκ] at h3
  omega

/-- Induction on the degree of an exponent. -/
theorem degree_induction {p : (σ →₀ ℕ) → Prop} (h0 : p 0)
    (h : ∀ κ l, (∀ κ' : σ →₀ ℕ, κ'.degree ≤ κ.degree → p κ') → p (κ + Finsupp.single l 1))
    (κ : σ →₀ ℕ) : p κ := by
  have h1 : ∀ (n : ℕ) (κ : σ →₀ ℕ), κ.degree = n → p κ := fun n => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro κ hκ
      rcases n with _ | n
      · rwa [(Finsupp.degree_eq_zero_iff κ).1 hκ]
      · obtain ⟨l, κ, rfl, h2⟩ := exists_eq_add_single hκ
        exact h κ l fun κ' hκ' => ih _ (by omega) κ' rfl
  exact h1 _ κ rfl

section Basic

variable [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']

theorem coeff_pderiv' (u : MvPowerSeries σ S) (κ : σ →₀ ℕ) (l : σ) :
    coeff κ (pderiv l u) = ((κ l : ℂ) + 1) • coeff (κ + Finsupp.single l 1) u := by
  rw [coeff_pderiv, Algebra.smul_def, mul_comm]
  simp

theorem coeff_add_single (u : MvPowerSeries σ S) (κ : σ →₀ ℕ) (l : σ) :
    coeff (κ + Finsupp.single l 1) u = ((κ l : ℂ) + 1)⁻¹ • coeff κ (pderiv l u) := by
  have h : (κ l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (κ l)
  rw [coeff_pderiv', inv_smul_smul₀ h]

/-- Series whose constant coefficients vanish, together with those of all derivatives, are zero. -/
theorem eq_zero_of_pderiv_mem {N : Set (MvPowerSeries σ S)} (h0 : ∀ u ∈ N, constantCoeff u = 0)
    (hN : ∀ u ∈ N, ∀ l, pderiv l u ∈ N) {u : MvPowerSeries σ S} (hu : u ∈ N) : u = 0 :=
  MvPowerSeries.ext fun κ => degree_induction (p := fun κ => ∀ u ∈ N, coeff κ u = 0) h0
    (fun κ l h u hu => by rw [coeff_add_single, h κ le_rfl _ (hN u hu l), smul_zero]) κ u hu

/-- A series is determined by its constant coefficient and its derivatives. -/
theorem eq_of_pderiv_eq {u v : MvPowerSeries σ S} (h : ∀ l, pderiv l u = pderiv l v)
    (h0 : constantCoeff u = constantCoeff v) : u = v :=
  sub_eq_zero.1 (eq_zero_of_pderiv_mem (N := {0, u - v})
    (by rintro w (rfl | rfl) <;> simp [h0]) (by rintro w (rfl | rfl) l <;> simp [h])
    (Set.mem_insert_of_mem _ rfl))

/-- A linear equation of first order has only the solution zero with the initial value zero. -/
theorem eq_zero_of_pderiv_eq_mul {u : MvPowerSeries σ S} {s : σ → MvPowerSeries σ S}
    (h : ∀ l, pderiv l u = s l * u) (h0 : constantCoeff u = 0) : u = 0 :=
  eq_zero_of_pderiv_mem (N := {v | ∃ w, v = w * u})
    (by rintro v ⟨w, rfl⟩; rw [map_mul, h0, mul_zero])
    (by
      rintro v ⟨w, rfl⟩ l
      refine ⟨w * s l + pderiv l w, ?_⟩
      rw [Derivation.leibniz, h, smul_eq_mul, smul_eq_mul]
      ring) ⟨1, (one_mul u).symm⟩

omit [Algebra ℂ S] in
theorem pderiv_map {R : Type*} [CommRing R] (f : R →+* S) (l : σ) (u : MvPowerSeries σ R) :
    pderiv l (map f u) = map f (pderiv l u) := by
  ext κ : 1
  rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]

/-- A linear map of the coefficients. -/
def mapCoeff (δ : S →ₗ[ℂ] S') : MvPowerSeries σ S →ₗ[ℂ] MvPowerSeries σ S' where
  toFun f κ := δ (coeff κ f)
  map_add' f g := funext fun κ => by rw [map_add, map_add]; rfl
  map_smul' c f := funext fun κ => by
    change δ (c • coeff κ f) = c • δ (coeff κ f)
    rw [map_smul]

theorem coeff_mapCoeff (δ : S →ₗ[ℂ] S') (f : MvPowerSeries σ S) (κ : σ →₀ ℕ) :
    coeff κ (mapCoeff δ f) = δ (coeff κ f) := rfl

theorem constantCoeff_mapCoeff (δ : S →ₗ[ℂ] S') (f : MvPowerSeries σ S) :
    constantCoeff (mapCoeff δ f) = δ (constantCoeff f) := rfl

/-- A derivation of the coefficients gives a derivation of the series. -/
theorem mapCoeff_mul {δ : S →ₗ[ℂ] S} (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (f g : MvPowerSeries σ S) :
    mapCoeff δ (f * g) = mapCoeff δ f * g + f * mapCoeff δ g := by
  classical
  ext κ
  simp only [coeff_mapCoeff, map_add, coeff_mul, map_sum, hδ, Finset.sum_add_distrib]

theorem toLinearMap_mul (δ : Derivation ℂ S S) (a b : S) :
    δ.toLinearMap (a * b) = δ.toLinearMap a * b + a * δ.toLinearMap b := by
  refine (δ.leibniz a b).trans ?_
  rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  rfl

theorem pderiv_mapCoeff (δ : S →ₗ[ℂ] S') (f : MvPowerSeries σ S) (l : σ) :
    pderiv l (mapCoeff δ f) = mapCoeff δ (pderiv l f) := by
  ext κ
  rw [coeff_mapCoeff, coeff_pderiv', coeff_pderiv', coeff_mapCoeff, map_smul]

end Basic

/-! ### The Taylor homomorphism -/

section Taylor

variable [Fintype σ] [CommRing R] [CommRing S] [Algebra ℂ S]

/-- The product `∏ D_l^{κ l}` of commuting maps. -/
def iteratedMap (D : σ → AddMonoid.End R) (hD : ∀ l l', Commute (D l) (D l')) (κ : σ →₀ ℕ) :
    AddMonoid.End R :=
  Finset.univ.noncommProd (fun l => D l ^ κ l) fun l _ l' _ _ => (hD l l').pow_pow _ _

theorem iteratedMap_add_single {D : σ → AddMonoid.End R} (hD : ∀ l l', Commute (D l) (D l'))
    (κ : σ →₀ ℕ) (l : σ) :
    iteratedMap D hD (κ + Finsupp.single l 1) = iteratedMap D hD κ * D l := by
  classical
  have h : ∀ κ : σ →₀ ℕ, iteratedMap D hD κ = (Finset.univ.erase l).noncommProd
      (fun l => D l ^ κ l) (fun l _ l' _ _ => (hD l l').pow_pow _ _) * D l ^ κ l := fun κ =>
    (Finset.noncommProd_erase_mul _ (Finset.mem_univ l) _ _).symm
  rw [h, h, mul_assoc, ← pow_succ]
  congr 1
  · refine Finset.noncommProd_congr rfl (fun x hx => ?_) _
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx), add_zero]
  · simp

variable {D : σ → AddMonoid.End R} (hD : ∀ l l', Commute (D l) (D l')) (ε : R →+* S)

/-- The series `∑ ε(D^κ f)/κ! η^κ`. -/
def taylorSeries (f : R) : MvPowerSeries σ S := fun κ =>
  (∏ l, ((κ l).factorial : ℂ))⁻¹ • ε (iteratedMap D hD κ f)

theorem constantCoeff_taylorSeries (f : R) : constantCoeff (taylorSeries hD ε f) = ε f := by
  have h : iteratedMap D hD 0 = 1 := (Finset.noncommProd_eq_pow_card _ _ _ 1 fun l _ =>
    pow_zero (D l)).trans (one_pow _)
  change (∏ l, (((0 : σ →₀ ℕ) l).factorial : ℂ))⁻¹ • ε (iteratedMap D hD 0 f) = _
  rw [h]
  simp

theorem pderiv_taylorSeries (f : R) (l : σ) :
    pderiv l (taylorSeries hD ε f) = taylorSeries hD ε (D l f) := by
  classical
  ext κ
  have h : (κ l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (κ l)
  have h1 : ∏ i, (((κ + Finsupp.single l 1 : σ →₀ ℕ) i).factorial : ℂ) =
      (κ l + 1) * ∏ i, ((κ i).factorial : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Finset.mul_prod_erase _ (fun i =>
      ((κ i).factorial : ℂ)) (Finset.mem_univ l), ← mul_assoc]
    congr 1
    · simp [Nat.factorial_succ]
    · refine Finset.prod_congr rfl fun x hx => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx), add_zero]
  rw [coeff_pderiv']
  change _ • (∏ i, (((κ + Finsupp.single l 1 : σ →₀ ℕ) i).factorial : ℂ))⁻¹ •
    ε (iteratedMap D hD (κ + Finsupp.single l 1) f) =
    (∏ i, ((κ i).factorial : ℂ))⁻¹ • ε (iteratedMap D hD κ (D l f))
  rw [h1, iteratedMap_add_single, smul_smul, mul_inv, mul_inv_cancel_left₀ h]
  rfl

theorem taylorSeries_add (f g : R) :
    taylorSeries hD ε (f + g) = taylorSeries hD ε f + taylorSeries hD ε g := funext fun κ => by
  change (_ : ℂ) • ε (iteratedMap D hD κ (f + g)) = (_ : ℂ) • ε _ + (_ : ℂ) • ε _
  rw [map_add, map_add, smul_add]

variable (hm : ∀ l f g, D l (f * g) = D l f * g + f * D l g)
include hm

theorem taylorSeries_mul (f g : R) :
    taylorSeries hD ε (f * g) = taylorSeries hD ε f * taylorSeries hD ε g := by
  let N : AddSubgroup (MvPowerSeries σ S) := AddSubgroup.closure
    {u | ∃ f g, u = taylorSeries hD ε (f * g) - taylorSeries hD ε f * taylorSeries hD ε g}
  have hN : ∀ f g, taylorSeries hD ε (f * g) - taylorSeries hD ε f * taylorSeries hD ε g ∈ N :=
    fun f g => AddSubgroup.subset_closure ⟨f, g, rfl⟩
  refine sub_eq_zero.1 (eq_zero_of_pderiv_mem (N := (N : Set (MvPowerSeries σ S)))
    (fun u hu => ?_) (fun u hu l => ?_) (hN f g))
  · induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨f, g, rfl⟩ := hu
      rw [map_sub, map_mul]
      simp only [constantCoeff_taylorSeries, map_mul, sub_self]
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | neg u _ hu => rw [map_neg, hu, neg_zero]
  · induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨f, g, rfl⟩ := hu
      have h : pderiv l (taylorSeries hD ε (f * g) - taylorSeries hD ε f * taylorSeries hD ε g) =
          (taylorSeries hD ε (D l f * g) - taylorSeries hD ε (D l f) * taylorSeries hD ε g) +
          (taylorSeries hD ε (f * D l g) - taylorSeries hD ε f * taylorSeries hD ε (D l g)) := by
        rw [map_sub, Derivation.leibniz, pderiv_taylorSeries, pderiv_taylorSeries,
          pderiv_taylorSeries, hm, taylorSeries_add]
        simp only [smul_eq_mul]
        ring
      rw [h]
      exact N.add_mem (hN _ _) (hN _ _)
    | zero => rw [map_zero]; exact N.zero_mem
    | add u v _ _ hu hv => rw [map_add]; exact N.add_mem hu hv
    | neg u _ hu => rw [map_neg]; exact N.neg_mem hu

/-- **The Taylor homomorphism** of commuting derivations. -/
def taylorHom : R →+* MvPowerSeries σ S where
  toFun := taylorSeries hD ε
  map_mul' := taylorSeries_mul hD ε hm
  map_add' := taylorSeries_add hD ε
  map_zero' := by
    have h := taylorSeries_add hD ε 0 0
    rwa [add_zero, left_eq_add] at h
  map_one' := by
    have h0 : ∀ l, D l 1 = 0 := fun l => by simpa using hm l 1 1
    have h := taylorSeries_add hD ε 0 0
    rw [add_zero, left_eq_add] at h
    refine eq_of_pderiv_eq (fun l => ?_) ?_
    · rw [pderiv_taylorSeries, h0, h, pderiv_one]
    · rw [constantCoeff_taylorSeries, map_one, map_one]

variable {hD ε hm}

theorem constantCoeff_taylorHom (f : R) : constantCoeff (taylorHom hD ε hm f) = ε f :=
  constantCoeff_taylorSeries hD ε f

theorem pderiv_taylorHom (f : R) (l : σ) :
    pderiv l (taylorHom hD ε hm f) = taylorHom hD ε hm (D l f) :=
  pderiv_taylorSeries hD ε f l

/-- The Taylor series of a constant. -/
theorem taylorHom_eq_C {f : R} (hf : ∀ l, D l f = 0) : taylorHom hD ε hm f = C (ε f) := by
  refine eq_of_pderiv_eq (fun l => ?_) ?_
  · rw [pderiv_taylorHom, hf, map_zero, pderiv_C]
  · rw [constantCoeff_taylorHom, constantCoeff_C]

end Taylor

end MolecularGround
