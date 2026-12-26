module

public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Extension
public import Mathlib.Analysis.Complex.Basic

/-!
# Algebraic functions of one variable in two fields

Two fields with a derivation contain elements `w` and `w'` with the derivative one. Square roots of
polynomials in `w` generate a field `K`. If the same polynomials in `w'` have square roots in the
second field, then `K` maps to it, and the map respects the derivations (`exists_common_field`).
-/

open Polynomial

@[expose] public noncomputable section

namespace MolecularGround

section Range

variable {F E : Type*} [Field F] [Field E]

/-- A derivation that maps a subfield to itself is a derivation of the subfield. -/
theorem exists_derivation_of_range (f : F →+* E) (D : Derivation ℤ E E)
    (h : ∀ x, ∃ y, f y = D (f x)) : ∃ δ : Differential F, ∀ x, f (δ.deriv x) = D (f x) := by
  choose d hd using h
  have h1 : ∀ x y, d (x + y) = d x + d y := fun x y => f.injective (by
    rw [hd, map_add, map_add, map_add, hd, hd])
  refine ⟨⟨Derivation.mk' (AddMonoidHom.mk' d h1).toIntLinearMap fun x y => f.injective ?_⟩, hd⟩
  change f (d (x * y)) = f (x * d y + y * d x)
  rw [hd, map_mul, Derivation.leibniz, map_add, map_mul, map_mul, hd, hd]
  rfl

/-- Compatibility with a derivation passes to quotients. -/
theorem deriv_div_compatible {δ : Differential F} (f : F →+* E) (D : Derivation ℤ E E) {a b : F}
    (hb : b ≠ 0) (ha' : f (δ.deriv a) = D (f a)) (hb' : f (δ.deriv b) = D (f b)) :
    f (δ.deriv (a / b)) = D (f (a / b)) := by
  have h1 : b * (a / b) = a := mul_div_cancel₀ _ hb
  have h2 := congrArg f (δ.deriv.leibniz b (a / b))
  have h3 := D.leibniz (f b) (f (a / b))
  rw [h1, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha', hb'] at h2
  rw [← map_mul, h1, smul_eq_mul, smul_eq_mul] at h3
  exact mul_left_cancel₀ ((map_ne_zero f).2 hb) (add_right_cancel (h2.symm.trans h3))

end Range

section Common

variable {E E' : Type*} [Field E] [Algebra ℂ E] [Field E'] [Algebra ℂ E']

theorem exists_eq_derivation {D : E →+ E} (hD : ∀ x y, D (x * y) = x * D y + y * D x)
    (hc : ∀ c, D (algebraMap ℂ E c) = 0) :
    ∃ D₁ : Derivation ℂ E E, (D₁ : E →ₗ[ℂ] E).toAddMonoidHom = D :=
  ⟨Derivation.mk' { D with
    map_smul' := fun c x => by
      change D (c • x) = c • D x
      rw [Algebra.smul_def, hD, hc, mul_zero, add_zero, Algebra.smul_def] } hD, rfl⟩

theorem derivation_aeval {D : Derivation ℂ E E} {w : E} (hw : D w = 1) (p : ℂ[X]) :
    D (aeval w p) = aeval w (derivative p) := by
  rw [D.map_aeval, hw, smul_eq_mul, mul_one]

theorem aeval_injective {D : Derivation ℂ E E} {w : E} (hw : D w = 1) :
    Function.Injective (aeval w : ℂ[X] →ₐ[ℂ] E) := by
  refine (injective_iff_map_eq_zero _).2 fun p => ?_
  induction h : p.natDegree generalizing p with
  | zero =>
    intro hp
    rw [eq_C_of_natDegree_eq_zero h, aeval_C, map_eq_zero] at hp
    rw [eq_C_of_natDegree_eq_zero h, hp, map_zero]
  | succ n ih =>
    intro hp
    have h1 := ih (derivative p) (by rw [natDegree_derivative, h]; rfl) (by
      rw [← derivation_aeval hw, hp, map_zero])
    have h2 := derivative_eq_zero.1 h1
    omega

/-- Rational functions as elements of the field. -/
def ratAt {D : Derivation ℂ E E} {w : E} (hw : D w = 1) : RatFunc ℂ →ₐ[ℂ] E :=
  RatFunc.liftAlgHom (aeval w)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_injective hw))

theorem ratAt_algebraMap {D : Derivation ℂ E E} {w : E} (hw : D w = 1) (p : ℂ[X]) :
    ratAt hw (algebraMap _ _ p) = aeval w p := by
  have h := RatFunc.liftAlgHom_apply_div (aeval w)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_injective hw)) p 1
  rwa [map_one, map_one, div_one, div_one] at h

/-- A derivation that is the derivative on polynomials is compatible with the one of the field. -/
theorem ratAt_derivation {D : Derivation ℂ E E} {w : E} (hw : D w = 1)
    {δ : Differential (RatFunc ℂ)}
    (hd : ∀ p : ℂ[X], δ.deriv (algebraMap _ _ p) = algebraMap _ _ (derivative p)) (x : RatFunc ℂ) :
    ratAt hw (δ.deriv x) = D (ratAt hw x) := by
  induction x using RatFunc.induction_on with
  | f p q hq =>
    have h1 : ∀ p : ℂ[X], ratAt hw (δ.deriv (algebraMap _ _ p)) = D (ratAt hw (algebraMap _ _ p)) :=
      fun p => by rw [hd, ratAt_algebraMap, ratAt_algebraMap, derivation_aeval hw]
    exact deriv_div_compatible (ratAt hw : RatFunc ℂ →+* E) (D.restrictScalars ℤ)
      (RatFunc.algebraMap_ne_zero hq) (h1 p) (h1 q)

theorem exists_ratDerivation {D : Derivation ℂ E E} {w : E} (hw : D w = 1) :
    ∃ δ : Differential (RatFunc ℂ),
      ∀ p : ℂ[X], δ.deriv (algebraMap _ _ p) = algebraMap _ _ (derivative p) := by
  obtain ⟨d, hd⟩ := exists_derivation_of_range (ratAt hw : RatFunc ℂ →+* E) (D.restrictScalars ℤ)
    fun x => by
      induction x using RatFunc.induction_on with
      | f p q hq =>
        refine ⟨(algebraMap _ _ q)⁻¹ ^ 2 * (algebraMap _ _ q * algebraMap _ _ (derivative p) -
          algebraMap _ _ p * algebraMap _ _ (derivative q)), ?_⟩
        change ratAt hw _ = D (ratAt hw _)
        rw [map_div₀, Derivation.leibniz_div]
        simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, ratAt_algebraMap,
          derivation_aeval hw]
  refine ⟨d, fun p => (ratAt hw).toRingHom.injective ((hd _).trans ?_)⟩
  change D (ratAt hw _) = ratAt hw _
  rw [ratAt_algebraMap, ratAt_algebraMap, derivation_aeval hw]

/-- **The common field.** -/
theorem exists_common_field {E E' : Type} [Field E] [Algebra ℂ E] [Field E'] [Algebra ℂ E']
    {D : E →+ E} (hD : ∀ x y, D (x * y) = x * D y + y * D x) (hDc : ∀ c, D (algebraMap ℂ E c) = 0)
    {D' : E' →+ E'} (hD' : ∀ x y, D' (x * y) = x * D' y + y * D' x)
    (hDc' : ∀ c, D' (algebraMap ℂ E' c) = 0) {w : E} {w' : E'} (hw : D w = 1) (hw' : D' w' = 1)
    {α : Type} [Finite α] (p : α → ℂ[X]) (s : α → E) (s' : α → E')
    (hs : ∀ i, s i ^ 2 * aeval w (p i) = 1) (hs' : ∀ i, s' i ^ 2 * aeval w' (p i) = 1) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (d : K → K) (f : K →ₐ[ℂ] E) (f' : K →ₐ[ℂ] E'),
      (∀ x, f (d x) = D (f x)) ∧ (∀ x, f' (d x) = D' (f' x)) ∧ (∃ x, f x = w ∧ f' x = w') ∧
        ∀ i, ∃ x, f x = s i := by
  obtain ⟨D, rfl⟩ := exists_eq_derivation hD hDc
  obtain ⟨D', rfl⟩ := exists_eq_derivation hD' hDc'
  obtain ⟨d, hd⟩ := exists_ratDerivation hw
  let _ : Differential E := ⟨D.restrictScalars ℤ⟩
  let _ : Differential E' := ⟨D'.restrictScalars ℤ⟩
  let _ : Algebra (RatFunc ℂ) E := (ratAt hw).toRingHom.toAlgebra
  let _ : Algebra (RatFunc ℂ) E' := (ratAt hw').toRingHom.toAlgebra
  have : IsScalarTower ℂ (RatFunc ℂ) E := IsScalarTower.of_algebraMap_eq fun c =>
    ((ratAt hw).commutes c).symm
  have : IsScalarTower ℂ (RatFunc ℂ) E' := IsScalarTower.of_algebraMap_eq fun c =>
    ((ratAt hw').commutes c).symm
  have : DifferentialAlgebra (RatFunc ℂ) E := ⟨fun x => (ratAt_derivation hw hd x).symm⟩
  have : DifferentialAlgebra (RatFunc ℂ) E' := ⟨fun x => (ratAt_derivation hw' hd x).symm⟩
  -- the square roots
  have h1 : ∀ i, p i ≠ 0 := fun i hi => by
    have h2 := hs i
    rw [hi, map_zero, mul_zero] at h2
    exact zero_ne_one h2
  let q : α → (RatFunc ℂ)[X] := fun i => X ^ 2 - C (algebraMap _ _ (p i))⁻¹
  have h2 : ∀ i, aeval (s i) (q i) = 0 := fun i => by
    have h3 : algebraMap (RatFunc ℂ) E (algebraMap _ _ (p i))⁻¹ = (aeval w (p i))⁻¹ := by
      rw [map_inv₀]
      exact congrArg _ (ratAt_algebraMap hw _)
    simp only [q, map_sub, map_pow, aeval_X, aeval_C, h3]
    rw [eq_inv_of_mul_eq_one_left (hs i), sub_self]
  have h3 : ∀ i, (q i).Monic := fun i => monic_X_pow_sub_C _ two_ne_zero
  have h4 : ∀ i, ((q i).map (algebraMap (RatFunc ℂ) E')).Splits := fun i => by
    have h5 : (q i).map (algebraMap (RatFunc ℂ) E') = (X - C (s' i)) * (X + C (s' i)) := by
      have h6 : algebraMap (RatFunc ℂ) E' (algebraMap _ _ (p i))⁻¹ = s' i ^ 2 := by
        rw [map_inv₀, eq_inv_of_mul_eq_one_left (hs' i)]
        exact congrArg _ (ratAt_algebraMap hw' _)
      simp only [q, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, h6, map_pow]
      ring
    rw [h5]
    exact (Splits.X_sub_C _).mul (Splits.X_add_C _)
  have hK : ∀ x ∈ Set.range s, IsIntegral (RatFunc ℂ) x ∧
      ((minpoly (RatFunc ℂ) x).map (algebraMap (RatFunc ℂ) E')).Splits := by
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨q i, h3 i, h2 i⟩, (h4 i).of_dvd ((h3 i).map _).ne_zero
      (Polynomial.map_dvd _ (minpoly.dvd _ _ (h2 i)))⟩
  obtain ⟨φ⟩ := IntermediateField.nonempty_algHom_adjoin_of_splits hK
  have : FiniteDimensional (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ) (Set.range s)) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hK x hx).1
  let K := IntermediateField.adjoin (RatFunc ℂ) (Set.range s)
  refine ⟨K, inferInstance, inferInstance, Differential.deriv, K.val.restrictScalars ℂ,
    φ.restrictScalars ℂ, fun x => ?_, fun x => ?_,
    ⟨algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] _ X), ?_, ?_⟩,
    fun i => ⟨⟨s i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩⟩
  · exact Differential.algHom_deriv' K.val Subtype.val_injective x
  · exact Differential.algHom_deriv' φ φ.toRingHom.injective x
  · exact (K.val.commutes _).trans ((ratAt_algebraMap hw X).trans (aeval_X _))
  · exact (φ.commutes _).trans ((ratAt_algebraMap hw' X).trans (aeval_X _))

end Common

end MolecularGround
