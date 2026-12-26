module

public import MolecularGround.Analysis.RootField

/-!
# The operators of the tags at a root

The inverse distances solve quadratic equations over the functions of the position on the ray, and
the multipoles are polynomials in them. At a root the parameter of the ray is `w = σ²`.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

/-- The first multipole is a sum of inverse distances. -/
theorem tagPoly_zero {A : Type*} [CommRing A] [Algebra ℂ A] {k : ℕ} (mol : Molecule)
    (χ : Fin k → A) (χ' : Fin k → Fin k → A) (x : Fin k → Fin 3 → A) :
    tagPoly mol χ χ' x 0 = MvPolynomial.C (∑ i, (χ i - ∑ a, (mol.charge a : ℂ) • χ i) +
      ∑ i, ∑ j, if i < j then χ' i j else 0) := by
  simp only [tagPoly, multipolePoly, MvPolynomial.eval_C, ite_true, map_add, map_sum, map_sub,
    Algebra.smul_def]

/-- The parameter of the ray far away and near the root in one field. -/
theorem exists_field_infinity_root {α : Type} [Finite α] (p : α → Polynomial ℂ) (s : α → ℂ⸨X⸩)
    (hs : ∀ i, s i ^ 2 * Polynomial.aeval Rays.farParam (p i) = 1) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (d : K → K) (f f' : K →ₐ[ℂ] ℂ⸨X⸩),
      (∀ x, f (d x) = shiftDeriv (0 : Derivation ℂ ℂ ℂ) (-1) 1 (f x)) ∧
      (∀ x, f' (d x) = shiftDeriv (0 : Derivation ℂ ℂ ℂ) (1 / 2) (-2) (f' x)) ∧
      (∃ x, f x = Rays.farParam ∧ f' x = rootParam) ∧ ∀ i, ∃ x, f x = s i := by
  have hp0 : ∀ i, p i ≠ 0 := fun i h => by
    have h1 := hs i
    rw [h, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  choose m χ₀ hm hχ₀ using fun i => exists_root_sqrt (hp0 i)
  have h1 : ∀ (α : ℂ) (e : ℤ) (x y : ℂ⸨X⸩), (shiftDeriv (0 : Derivation ℂ ℂ ℂ) α e).toAddMonoidHom
      (x * y) = x * (shiftDeriv (0 : Derivation ℂ ℂ ℂ) α e).toAddMonoidHom y +
        y * (shiftDeriv (0 : Derivation ℂ ℂ ℂ) α e).toAddMonoidHom x := fun α e x y => by
    refine (shiftDeriv_mul 0 α e x y).trans ?_
    rw [add_comm, mul_comm (shiftDeriv 0 α e x) y]
    rfl
  exact exists_common_field (h1 (-1) 1) (shiftDeriv_zero_algebraMap _ _) (h1 (1 / 2) (-2))
    (shiftDeriv_zero_algebraMap _ _) ((shiftDeriv_zero_single _ _ _ _).trans (by norm_num))
    ((shiftDeriv_zero_single _ _ _ _).trans (by norm_num)) p _ _ hs hχ₀

namespace Rays

variable {ι Q Q' : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι) [CommRing Q] [Algebra ℂ Q]
  [CommRing Q'] [Algebra ℂ Q'] {k : ℕ}

/-- A linear function of the position on the ray. -/
def coordAt (U : ι → ℂ) (w : Q) : MvPowerSeries ι Q := ∑ a, lift (C (U a)) * R.pointAt w a

/-- The square of the length of a vector that depends linearly on the position on the ray. -/
def sqAt (U : Fin 3 → ι → ℂ) (w : Q) : MvPowerSeries ι Q := ∑ j, R.coordAt (U j) w ^ 2

/-- The multipoles on the ray. The position of the tag `i` has the coordinates `W i`, the inverse of
its length is `χ (i, i)`, and `χ (i, j)` is the inverse distance of two tags. -/
def multipoleAt (mol : Molecule) (W : Fin k → Fin 3 → ι → ℂ) (w : Q)
    (χ : Fin k × Fin k → MvPowerSeries ι Q) (h : ℕ) : MvPolynomial (Fin 3) (MvPowerSeries ι Q) :=
  tagPoly mol (fun i => χ (i, i)) (fun i j => χ (i, j)) (fun i j => R.coordAt (W i j) w) h

theorem map_coordAt (f : Q →ₐ[ℂ] Q') (U : ι → ℂ) (w : Q) :
    map (f : Q →+* Q') (R.coordAt U w) = R.coordAt U (f w) := by
  simp only [coordAt, map_sum, map_mul, map_lift, map_pointAt]

theorem map_sqAt (f : Q →ₐ[ℂ] Q') (U : Fin 3 → ι → ℂ) (w : Q) :
    map (f : Q →+* Q') (R.sqAt U w) = R.sqAt U (f w) := by
  simp only [sqAt, map_sum, map_pow, map_coordAt]

theorem map_multipoleAt (mol : Molecule) (W : Fin k → Fin 3 → ι → ℂ) (f : Q →ₐ[ℂ] Q') (w : Q)
    (χ : Fin k × Fin k → MvPowerSeries ι Q) (h : ℕ) :
    (R.multipoleAt mol W w χ h).map (map (f : Q →+* Q')) =
      R.multipoleAt mol W (f w) (fun p => map (f : Q →+* Q') (χ p)) h := by
  refine (map_tagPoly mol (mapAlgHom f) _ _ _ h).trans ?_
  exact congrArg (fun x => tagPoly mol _ _ x h) (funext₂ fun i j => R.map_coordAt f _ w)

/-- The constant term of the square of a length is a polynomial in the parameter of the ray. -/
def sqPoly (U : Fin 3 → ι → ℂ) : Polynomial ℂ := constantCoeff (R.sqAt U Polynomial.X)

theorem aeval_sqPoly (U : Fin 3 → ι → ℂ) (w : Q) :
    Polynomial.aeval w (R.sqPoly U) = constantCoeff (R.sqAt U w) := by
  have h := congrArg constantCoeff (R.map_sqAt (Polynomial.aeval w) U Polynomial.X)
  rwa [constantCoeff_map, Polynomial.aeval_X] at h

/-! ### At the root -/

/-- The derivative in the parameter `w = σ²`. -/
def rootDeriv : (Polynomial ℂ)⸨X⸩ →+ (Polynomial ℂ)⸨X⸩ :=
  (shiftDeriv logDerivation (1 / 2) (-2)).toAddMonoidHom

/-- The operators of the tags near the root. -/
def rootOperator (mol : Molecule) (W : Fin k → Fin 3 → ι → ℂ)
    (χ : Fin k × Fin k → MvPowerSeries ι ℂ⸨X⸩) : RayOperator ι ℂ⸨X⸩ :=
  R.operatorAt rootParam (R.matrixAt rootParam)⁻¹ (R.multipoleAt mol W rootParam χ)

/-- Power series as Laurent series. -/
def seriesHom : PowerSeries ℂ →ₐ[ℂ] ℂ⸨X⸩ :=
  { HahnSeries.ofPowerSeries ℤ ℂ with
    commutes' := fun c => (HahnSeries.ofPowerSeries_C c).trans (algebraMap_laurent c).symm }

theorem seriesHom_apply (f : PowerSeries ℂ) : seriesHom f = HahnSeries.ofPowerSeries ℤ ℂ f := rfl

theorem coeff_seriesHom_of_neg (f : PowerSeries ℂ) {k : ℤ} (hk : k < 0) :
    (seriesHom f).coeff k = 0 := by
  rw [seriesHom_apply, HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨n, hn⟩
  exact absurd (hn ▸ hk) (by simp)

theorem rootParam_eq : rootParam = seriesHom (PowerSeries.X ^ 2) := by
  rw [seriesHom_apply, HahnSeries.ofPowerSeries_X_pow, rootParam]
  rfl

/-- The inverse matrix is regular at the root. -/
theorem exists_regular_inverse (h : IsUnit (R.matrixAt (0 : ℂ)).det) :
    ∃ N : Matrix ι ι (MvPowerSeries ι (PowerSeries ℂ)),
      N * R.matrixAt (PowerSeries.X ^ 2) = 1 ∧
      N.map (map (seriesHom : _ →+* _)) = (R.matrixAt rootParam)⁻¹ := by
  let M := R.matrixAt (PowerSeries.X ^ 2 : PowerSeries ℂ)
  have h1 : IsUnit M.det := by
    let ev : PowerSeries ℂ →ₐ[ℂ] ℂ :=
      { PowerSeries.constantCoeff with commutes' := fun c => PowerSeries.constantCoeff_C c }
    have h2 : M.map (map (ev : _ →+* ℂ)) = R.matrixAt (0 : ℂ) := by
      rw [map_matrixAt]
      have h3 : ev PowerSeries.X = 0 := PowerSeries.constantCoeff_X
      rw [map_pow, h3, zero_pow two_ne_zero]
    rw [← h2, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_constantCoeff,
      constantCoeff_map] at h
    exact isUnit_iff_constantCoeff.2 (PowerSeries.isUnit_iff_constantCoeff.2 h)
  refine ⟨M⁻¹, Matrix.nonsing_inv_mul _ h1, (Matrix.inv_eq_left_inv ?_).symm⟩
  rw [rootParam_eq, ← map_matrixAt, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ h1]
  exact Matrix.map_one _ (map_zero _) (map_one _)

end Rays

end MolecularGround
