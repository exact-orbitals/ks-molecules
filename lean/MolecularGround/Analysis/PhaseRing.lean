module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# The ring of the parameters `λ` and `ℓ`

The coefficients of the formal solutions are polynomials in a logarithm `ℓ` and in the numbers `λ`
and `1/λ`. They form the ring `PhaseRing`.
-/

open LaurentPolynomial

@[expose] public noncomputable section

namespace MolecularGround

/-- The ring `ℂ[ℓ][λ, 1/λ]`. -/
abbrev PhaseRing := LaurentPolynomial (Polynomial ℂ)

namespace PhaseRing

/-- The parameter `ℓ`. -/
def log : PhaseRing := C Polynomial.X

/-- The power `λⁿ`. -/
def lam (n : ℤ) : PhaseRing := T n

/-- The derivative `∂/∂ℓ` as a linear map. -/
def logDerivMap : PhaseRing →ₗ[ℂ] PhaseRing where
  toFun f := AddMonoidAlgebra.ofCoeff (f.coeff.mapRange Polynomial.derivative (map_zero _))
  map_add' f g := by ext n : 1; simp
  map_smul' c f := by ext n : 1; simp

theorem coeff_logDerivMap (f : PhaseRing) (n : ℤ) :
    (logDerivMap f).coeff n = Polynomial.derivative (f.coeff n) := by
  simp [logDerivMap]

theorem logDerivMap_C_mul_T (p : Polynomial ℂ) (n : ℤ) :
    logDerivMap (C p * T n) = C (Polynomial.derivative p) * T n := by
  ext m : 1
  rw [coeff_logDerivMap, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

/-- The derivative `∂/∂ℓ`. -/
def logDeriv : Derivation ℂ PhaseRing PhaseRing :=
  Derivation.mk' logDerivMap fun f g => by
    induction f using LaurentPolynomial.induction_on' with
    | add f f' h h' =>
      simp only [add_mul, map_add, h, h', smul_eq_mul, mul_add]
      ring
    | C_mul_T n a =>
      induction g using LaurentPolynomial.induction_on' with
      | add g g' h h' =>
        simp only [mul_add, map_add, h, h', smul_eq_mul, add_mul]
        ring
      | C_mul_T m b =>
        have h : C a * T n * (C b * T m) = (C (a * b) * T (n + m) : PhaseRing) := by
          rw [map_mul, T_add]
          ring
        rw [h, logDerivMap_C_mul_T, logDerivMap_C_mul_T, logDerivMap_C_mul_T,
          Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, T_add]
        ring

theorem logDeriv_log : logDeriv log = 1 := by
  have h := logDerivMap_C_mul_T Polynomial.X 0
  rwa [T_zero, mul_one, mul_one, Polynomial.derivative_X, map_one] at h

theorem logDeriv_lam (n : ℤ) : logDeriv (lam n) = 0 := by
  have h := logDerivMap_C_mul_T 1 n
  rwa [Polynomial.derivative_one, map_zero, zero_mul, map_one, one_mul] at h

theorem lam_mul (m n : ℤ) : lam m * lam n = lam (m + n) := (T_add m n).symm

theorem lam_zero : lam 0 = 1 := T_zero

/-! ### Values -/

/-- The value at `ℓ = l` and `λ = x ≠ 0`. -/
def eval (l : ℂ) (x : ℂˣ) : PhaseRing →ₐ[ℂ] ℂ :=
  { eval₂ (Polynomial.evalRingHom l) x with
    commutes' := fun c => (eval₂_C (Polynomial.evalRingHom l) x (Polynomial.C c)).trans
      Polynomial.eval_C }

theorem eval_apply (l : ℂ) (x : ℂˣ) (f : PhaseRing) :
    eval l x f = eval₂ (Polynomial.evalRingHom l) x f := rfl

theorem eval_log (l : ℂ) (x : ℂˣ) : eval l x log = l := by
  rw [eval_apply, log, eval₂_C, Polynomial.coe_evalRingHom, Polynomial.eval_X]

theorem eval_lam (l : ℂ) (x : ℂˣ) (n : ℤ) : eval l x (lam n) = (x : ℂ) ^ n := by
  rw [eval_apply, lam, eval₂_T, Units.val_zpow_eq_zpow_val]

/-- An element is zero if its values for real `ℓ` and positive `λ` are zero. -/
theorem eq_zero_of_eval {f : PhaseRing}
    (h : ∀ (l x : ℝ) (hx : 0 < x), eval l (Units.mk0 x (Complex.ofReal_ne_zero.2 hx.ne')) f = 0) :
    f = 0 := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  suffices p = 0 by
    rw [this, map_zero] at hp
    exact ((isUnit_T (n : ℤ)).mul_left_eq_zero).1 hp.symm
  have h1 : ∀ l x : ℝ, 0 < x → (p.map (Polynomial.evalRingHom (l : ℂ))).eval (x : ℂ) = 0 :=
    fun l x hx => by
      have h2 := congrArg (eval l (Units.mk0 x (Complex.ofReal_ne_zero.2 hx.ne'))) hp
      rw [map_mul, h l x hx, zero_mul, eval_apply, eval₂_toLaurent] at h2
      rw [Polynomial.eval_map]
      exact h2
  have h2 : ∀ l : ℝ, p.map (Polynomial.evalRingHom (l : ℂ)) = 0 := fun l =>
    Polynomial.eq_zero_of_infinite_isRoot _
      (((Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn).mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact h1 l x hx))
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k =>
    Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_))
  rintro _ ⟨l, rfl⟩
  have h3 := congrArg (fun q => q.coeff k) (h2 l)
  simpa [Polynomial.coeff_map] using h3

/-! ### The powers of `λ` -/

/-- The coefficient of `λ⁻ⁿ`. -/
def grade (n : ℤ) : PhaseRing →ₗ[Polynomial ℂ] Polynomial ℂ where
  toFun f := f.coeff (-n)
  map_add' f g := by simp
  map_smul' c f := by simp

theorem grade_lam_mul (n m : ℤ) (f : PhaseRing) : grade n (lam m * f) = grade (n + m) f := by
  change ((AddMonoidAlgebra.single m 1 : PhaseRing) * f).coeff (-n) = f.coeff (-(n + m))
  rw [show -n = m + -(n + m) by ring, AddMonoidAlgebra.coeff_single_mul_add, one_mul]

theorem grade_logDeriv (n : ℤ) (f : PhaseRing) :
    grade n (logDeriv f) = Polynomial.derivative (grade n f) := coeff_logDerivMap f _

end PhaseRing

end MolecularGround
