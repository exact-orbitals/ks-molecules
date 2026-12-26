module

public import MolecularGround.Analysis.DirectionSeries

/-!
# Rays with a displacement

The rays are `(z v(η) + a(η))`, where `v = V / r` is the unit vector in the direction `V(η)` and the
displacement `a` is the gradient of the phase `κ`, up to a factor. With `z = D / ε + z₀(η)` a point
is `ξ(ε, η) / ε`. This file has the relations between these series.
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

/-- Directions `V`, their length `r`, a phase `κ`, and a point `z₀` on each ray. The last two depend
only on the direction. -/
structure Rays (ι : Type*) [Fintype ι] [DecidableEq ι] where
  rate : ℂ
  V : ι → MvPowerSeries ι ℂ
  r : MvPowerSeries ι ℂ
  κ : MvPowerSeries ι ℂ
  z₀ : MvPowerSeries ι ℂ
  rate_ne : rate ≠ 0
  pderiv_V : ∀ l a, pderiv l (V a) = if l = a then 1 else 0
  r_sq : ∑ a, V a * V a = r * r
  r_zero : constantCoeff r = rate
  radial_κ : ∑ a, V a * pderiv a κ = 0
  radial_z₀ : ∑ a, V a * pderiv a z₀ = 0

theorem sum_smul_derivation {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A] (c : ι → A)
    (d : ι → Derivation ℂ A A) (f : A) : (∑ a, c a • d a) f = ∑ a, c a * d a f :=
  (congrFun (map_sum (FunLike.coeAddMonoidHom (Derivation ℂ A A) A A) _ _) f).trans
    (Finset.sum_apply _ _ _)

theorem two_mul_half {ι : Type*} : (2 : MvPowerSeries ι ℂ) * C (1 / 2) = 1 := by
  rw [show (2 : MvPowerSeries ι ℂ) = C 2 from (map_ofNat C 2).symm, ← map_mul]
  norm_num

namespace Rays

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι)

/-! ### Series in the direction -/

theorem r_mul_inv : R.r * R.r⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by rw [R.r_zero]; exact R.rate_ne)

theorem pderiv_r (l : ι) : pderiv l R.r = R.V l * R.r⁻¹ := by
  have h := congrArg (pderiv l) R.r_sq
  simp only [map_sum, Derivation.leibniz, R.pderiv_V, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  linear_combination (-R.r⁻¹ * C (1 / 2)) * h - pderiv l R.r * R.r_mul_inv +
    (R.V l * R.r⁻¹ - R.r * R.r⁻¹ * pderiv l R.r) * two_mul_half

/-- The vector `D v`. -/
def ϑ (a : ι) : MvPowerSeries ι ℂ := C R.rate * R.V a * R.r⁻¹

/-- The displacement of the ray. -/
def drift (a : ι) : MvPowerSeries ι ℂ := C R.rate⁻¹ * R.r * pderiv a R.κ

/-- The point of the ray with the parameter `z₀`. -/
def base (a : ι) : MvPowerSeries ι ℂ := C R.rate⁻¹ * R.z₀ * R.ϑ a + R.drift a

theorem C_rate_mul_inv : (C R.rate * C R.rate⁻¹ : MvPowerSeries ι ℂ) = 1 := by
  rw [← map_mul, mul_inv_cancel₀ R.rate_ne, map_one]

theorem sum_ϑ_sq : ∑ a, R.ϑ a * R.ϑ a = C R.rate * C R.rate := by
  have h : ∑ a, R.ϑ a * R.ϑ a = C R.rate * C R.rate * R.r⁻¹ * R.r⁻¹ * ∑ a, R.V a * R.V a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [ϑ]; ring
  rw [h, R.r_sq]
  linear_combination C R.rate * C R.rate * (R.r * R.r⁻¹ + 1) * R.r_mul_inv

theorem sum_ϑ_pderiv_κ : ∑ a, R.ϑ a * pderiv a R.κ = 0 := by
  have h : ∑ a, R.ϑ a * pderiv a R.κ = C R.rate * R.r⁻¹ * ∑ a, R.V a * pderiv a R.κ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [ϑ]; ring
  rw [h, R.radial_κ, mul_zero]

theorem sum_ϑ_drift : ∑ a, R.ϑ a * R.drift a = 0 := by
  have h : ∑ a, R.ϑ a * R.drift a = C R.rate⁻¹ * R.r * ∑ a, R.ϑ a * pderiv a R.κ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [drift]; ring
  rw [h, sum_ϑ_pderiv_κ, mul_zero]

theorem r_mul_pderiv_ϑ (l a : ι) : R.r * pderiv l (R.ϑ a) =
    (if l = a then C R.rate else 0) - R.ϑ a * (R.V l * R.r⁻¹) := by
  have h : pderiv l (R.ϑ a) * R.r + R.ϑ a * pderiv l R.r = C R.rate * pderiv l (R.V a) := by
    have h1 : R.ϑ a * R.r = C R.rate * R.V a := by
      rw [ϑ]
      linear_combination C R.rate * R.V a * R.r_mul_inv
    have h2 := congrArg (pderiv l) h1
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero] at h2
    linear_combination h2
  rw [R.pderiv_V, mul_ite, mul_one, mul_zero, R.pderiv_r] at h
  linear_combination h

theorem sum_ϑ_pderiv_ϑ (l : ι) : ∑ a, R.ϑ a * pderiv l (R.ϑ a) = 0 := by
  have h := congrArg (pderiv l) R.sum_ϑ_sq
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
    Finset.sum_add_distrib] at h
  linear_combination C (1 / 2) * h - (∑ a, R.ϑ a * pderiv l (R.ϑ a)) * two_mul_half

theorem sum_ϑ_pderiv_drift (l : ι) : ∑ a, R.ϑ a * pderiv l (R.drift a) = -pderiv l R.κ := by
  have h := congrArg (pderiv l) R.sum_ϑ_drift
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero, Finset.sum_add_distrib] at h
  have h1 : ∑ a, R.drift a * pderiv l (R.ϑ a) = pderiv l R.κ := by
    have h2 : ∀ a, R.drift a * pderiv l (R.ϑ a) = C R.rate⁻¹ * ((if l = a then C R.rate *
        pderiv a R.κ else 0) - R.V l * R.r⁻¹ * (R.ϑ a * pderiv a R.κ)) := fun a => by
      have h3 := R.r_mul_pderiv_ϑ l a
      split_ifs at h3 ⊢ <;> rw [drift] <;> linear_combination C R.rate⁻¹ * pderiv a R.κ * h3
    simp only [h2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, sum_ϑ_pderiv_κ]
    linear_combination pderiv l R.κ * R.C_rate_mul_inv
  linear_combination h - h1

/-! ### Series that depend only on the direction -/

/-- The derivation `∑ V_a ∂/∂η_a`. -/
def euler : Derivation ℂ (MvPowerSeries ι ℂ) (MvPowerSeries ι ℂ) :=
  ∑ a, R.V a • (pderiv a).restrictScalars ℂ

theorem euler_apply (f : MvPowerSeries ι ℂ) : R.euler f = ∑ a, R.V a * pderiv a f :=
  sum_smul_derivation _ _ _

theorem euler_r : R.euler R.r = R.r := by
  have h : R.euler R.r = R.r⁻¹ * ∑ a, R.V a * R.V a := by
    rw [euler_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [pderiv_r]; ring
  rw [h, R.r_sq]
  linear_combination R.r * R.r_mul_inv

theorem euler_V (a : ι) : R.euler (R.V a) = R.V a := by
  rw [euler_apply]
  simp only [R.pderiv_V, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem euler_inv : R.euler R.r⁻¹ = -R.r⁻¹ := by
  have h := congrArg R.euler R.r_mul_inv
  rw [Derivation.leibniz, euler_r, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
  linear_combination R.r⁻¹ * h - (R.euler R.r⁻¹ + R.r⁻¹) * R.r_mul_inv

/-- The derivatives lower the degree by one. -/
theorem euler_pderiv (a : ι) (f : MvPowerSeries ι ℂ) :
    R.euler (pderiv a f) = pderiv a (R.euler f) - pderiv a f := by
  have h : pderiv a (R.euler f) = pderiv a f + R.euler (pderiv a f) := by
    simp only [euler_apply, map_sum, Derivation.leibniz, smul_eq_mul, R.pderiv_V, mul_ite, mul_one,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      fun b => pderiv_comm a b f]
    ring
  rw [h, add_sub_cancel_left]

theorem euler_C (c : ℂ) : R.euler (C c) = 0 := R.euler.map_algebraMap c

theorem euler_ϑ (a : ι) : R.euler (R.ϑ a) = 0 := by
  simp only [ϑ, Derivation.leibniz, euler_V, euler_inv, euler_C, smul_eq_mul]
  ring

theorem euler_base (a : ι) : R.euler (R.base a) = 0 := by
  have h1 : R.euler (R.drift a) = 0 := by
    have h2 : R.euler R.κ = 0 := (R.euler_apply _).trans R.radial_κ
    simp only [drift, Derivation.leibniz, euler_pderiv, h2, euler_r, euler_C, smul_eq_mul, map_zero]
    ring
  have h2 : R.euler R.z₀ = 0 := (R.euler_apply _).trans R.radial_z₀
  simp only [base, map_add, Derivation.leibniz, h1, h2, euler_ϑ, euler_C, smul_zero, add_zero]

/-! ### Series in `ε` and the direction -/

/-- The number `ε`. -/
def ε {ι : Type*} : MvPowerSeries (Option ι) ℂ := X none

/-- The point on the ray, multiplied by `ε`. -/
def ξ (a : ι) : MvPowerSeries (Option ι) ℂ := constHom (R.ϑ a) + ε * constHom (R.base a)

/-- The parameter of the point on the ray, multiplied by `ε`. -/
def ζ : MvPowerSeries (Option ι) ℂ := C R.rate + ε * constHom R.z₀

omit [DecidableEq ι] in
theorem constHom_C (c : ℂ) : (constHom (C c) : MvPowerSeries (Option ι) ℂ) = C c := by
  refine eq_of_pderiv_eq (fun l => ?_) (constantCoeff_substHom _ _)
  rw [pderiv_C]
  rcases l with _ | l
  · exact pderiv_none_constHom _
  · rw [pderiv_some_constHom, pderiv_C, map_zero]

theorem pderiv_none_ξ (a : ι) : pderiv none (R.ξ a) = constHom (R.base a) := by
  rw [ξ, map_add, pderiv_none_constHom, zero_add, Derivation.leibniz, pderiv_none_constHom, ε,
    pderiv_X_self, smul_zero, zero_add, smul_eq_mul, mul_one]

theorem pderiv_some_ξ (l a : ι) : pderiv (some l) (R.ξ a) =
    constHom (pderiv l (R.ϑ a)) + ε * constHom (pderiv l (R.base a)) := by
  rw [ξ, map_add, pderiv_some_constHom, Derivation.leibniz, pderiv_some_constHom, ε,
    pderiv_X_of_ne (Option.some_ne_none l).symm, smul_zero, add_zero, smul_eq_mul]

theorem pderiv_base (l a : ι) : pderiv l (R.base a) = C R.rate⁻¹ * (pderiv l R.z₀ * R.ϑ a +
    R.z₀ * pderiv l (R.ϑ a)) + pderiv l (R.drift a) := by
  simp only [base, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul]
  ring

theorem sum_ϑ_base : ∑ a, R.ϑ a * R.base a = C R.rate * R.z₀ := by
  have h : ∑ a, R.ϑ a * R.base a = C R.rate⁻¹ * R.z₀ * ∑ a, R.ϑ a * R.ϑ a +
      ∑ a, R.ϑ a * R.drift a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [base]; ring
  rw [h, sum_ϑ_drift, sum_ϑ_sq]
  linear_combination C R.rate * R.z₀ * R.C_rate_mul_inv

theorem sum_base_sq : ∑ a, R.base a * R.base a = R.z₀ * R.z₀ + ∑ a, R.drift a * R.drift a := by
  have h : ∑ a, R.base a * R.base a = (C R.rate⁻¹ * R.z₀) * (C R.rate⁻¹ * R.z₀) *
      ∑ a, R.ϑ a * R.ϑ a + 2 * (C R.rate⁻¹ * R.z₀) * ∑ a, R.ϑ a * R.drift a +
      ∑ a, R.drift a * R.drift a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [base]; ring
  rw [h, sum_ϑ_drift, sum_ϑ_sq]
  linear_combination R.z₀ * R.z₀ * (C R.rate * C R.rate⁻¹ + 1) * R.C_rate_mul_inv

theorem sum_ϑ_pderiv_base (l : ι) :
    ∑ a, R.ϑ a * pderiv l (R.base a) = C R.rate * pderiv l R.z₀ - pderiv l R.κ := by
  have h : ∑ a, R.ϑ a * pderiv l (R.base a) = C R.rate⁻¹ * pderiv l R.z₀ * ∑ a, R.ϑ a * R.ϑ a +
      C R.rate⁻¹ * R.z₀ * ∑ a, R.ϑ a * pderiv l (R.ϑ a) +
      ∑ a, R.ϑ a * pderiv l (R.drift a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [pderiv_base]; ring
  rw [h, sum_ϑ_pderiv_drift, sum_ϑ_pderiv_ϑ, sum_ϑ_sq]
  linear_combination C R.rate * pderiv l R.z₀ * R.C_rate_mul_inv

/-- The square of the length of the point. -/
theorem sum_ξ_sq : ∑ a, R.ξ a * R.ξ a =
    R.ζ * R.ζ + ε * ε * constHom (∑ a, R.drift a * R.drift a) := by
  have h : ∑ a, R.ξ a * R.ξ a = constHom (∑ a, R.ϑ a * R.ϑ a) + 2 * ε *
      constHom (∑ a, R.ϑ a * R.base a) + ε * ε * constHom (∑ a, R.base a * R.base a) := by
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [ξ, map_mul, map_mul, map_mul]; ring
  rw [h, sum_ϑ_sq, sum_ϑ_base, sum_base_sq, ζ, map_mul, map_mul, map_add, map_mul, constHom_C]
  ring

theorem sum_ϑ_pderiv_ξ (l : ι) : ∑ a, constHom (R.ϑ a) * pderiv (some l) (R.ξ a) =
    ε * constHom (C R.rate * pderiv l R.z₀ - pderiv l R.κ) := by
  have h : ∑ a, constHom (R.ϑ a) * pderiv (some l) (R.ξ a) =
      constHom (∑ a, R.ϑ a * pderiv l (R.ϑ a)) +
      ε * constHom (∑ a, R.ϑ a * pderiv l (R.base a)) := by
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [pderiv_some_ξ, map_mul, map_mul]; ring
  rw [h, sum_ϑ_pderiv_ϑ, sum_ϑ_pderiv_base, map_zero, zero_add]

/-- The coefficient of `ε ∂/∂ε`. -/
def slope (l : ι) : MvPowerSeries (Option ι) ℂ := C R.rate⁻¹ *
  (R.ζ * constHom (R.V l * R.r⁻¹) - ε * constHom (R.r * pderiv l R.z₀))

/-- The matrix that expresses the derivatives in the directions by those in the coordinates. -/
def jacobian : Matrix ι ι (MvPowerSeries (Option ι) ℂ) := fun l a =>
  (if l = a then R.ζ else 0) + ε * constHom (R.r * pderiv l (R.drift a))

theorem jacobian_eq (l a : ι) : R.jacobian l a =
    constHom R.r * pderiv (some l) (R.ξ a) + constHom (R.ϑ a) * R.slope l := by
  have h := congrArg constHom (R.r_mul_pderiv_ϑ l a)
  have h1 := congrArg constHom R.C_rate_mul_inv
  rw [jacobian, slope, pderiv_some_ξ, pderiv_base]
  split_ifs at h ⊢ <;>
    simp only [map_mul, map_add, map_sub, map_zero, map_one, constHom_C, ζ] at h h1 ⊢
  · linear_combination (-1 - ε * C R.rate⁻¹ * constHom R.z₀) * h - (constHom (R.ϑ a) *
      (constHom (R.V l) * constHom R.r⁻¹) + ε * constHom R.z₀) * h1
  · linear_combination (-1 - ε * C R.rate⁻¹ * constHom R.z₀) * h - (constHom (R.ϑ a) *
      (constHom (R.V l) * constHom R.r⁻¹)) * h1

theorem inv_mul_jacobian : R.jacobian⁻¹ * R.jacobian = 1 := by
  refine Matrix.nonsing_inv_mul _ (isUnit_iff_constantCoeff.2 ?_)
  have h : R.jacobian.map constantCoeff = R.rate • 1 := by
    ext l a
    have h1 : ∀ f, constantCoeff (ε * f : MvPowerSeries (Option ι) ℂ) = 0 := fun f => by
      rw [ε, map_mul, constantCoeff_X, zero_mul]
    simp only [Matrix.map_apply, jacobian, map_add, h1, ζ, apply_ite constantCoeff, map_zero,
      constantCoeff_C, add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (pow_ne_zero _ R.rate_ne).isUnit

theorem sum_V_pderiv (f : MvPowerSeries ι ℂ) :
    ∑ l, constHom (R.V l) * constHom (pderiv l f) = constHom (R.euler f) := by
  simp only [euler_apply, map_sum, map_mul]

theorem sum_V_pderiv_ξ (a : ι) : ∑ l, constHom (R.V l) * pderiv (some l) (R.ξ a) = 0 := by
  simp only [pderiv_some_ξ, mul_add, mul_left_comm _ ε, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_V_pderiv, euler_ϑ, euler_base, map_zero, mul_zero, add_zero]

theorem sum_V_slope :
    ∑ l, constHom (R.V l) * R.slope l = C R.rate⁻¹ * R.ζ * constHom R.r := by
  have h4 : ∑ l, constHom (R.V l) * R.slope l = C R.rate⁻¹ * (R.ζ * constHom R.r⁻¹ *
      constHom (∑ l, R.V l * R.V l) - ε * constHom R.r *
        ∑ l, constHom (R.V l) * constHom (pderiv l R.z₀)) := by
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [slope, map_mul]; ring
  have h5 := congrArg (constHom (S := ℂ)) R.r_mul_inv
  have h6 : R.euler R.z₀ = 0 := (R.euler_apply _).trans R.radial_z₀
  rw [h4, sum_V_pderiv, h6, R.r_sq, map_zero, map_mul]
  rw [map_mul, map_one] at h5
  linear_combination C R.rate⁻¹ * R.ζ * constHom R.r * h5

/-- The vector `ϑ` picks the direction of the ray. -/
theorem sum_ϑ_mul_inv (l : ι) : R.ζ * ∑ a, constHom (R.ϑ a) * R.jacobian⁻¹ a l =
    constHom (C R.rate * R.r⁻¹ * R.V l) := by
  have h4 : ∀ a, R.ζ * constHom (R.ϑ a) =
      ∑ b, constHom (C R.rate * R.r⁻¹ * R.V b) * R.jacobian b a := fun a => by
    have h5 : ∑ b, constHom (C R.rate * R.r⁻¹ * R.V b) * R.jacobian b a =
        constHom (C R.rate * R.r⁻¹) * (constHom R.r *
          ∑ l, constHom (R.V l) * pderiv (some l) (R.ξ a) +
            constHom (R.ϑ a) * ∑ l, constHom (R.V l) * R.slope l) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [jacobian_eq, map_mul]; ring
    have h6 := congrArg (constHom (S := ℂ)) R.r_mul_inv
    have h7 := congrArg (constHom (S := ℂ)) R.C_rate_mul_inv
    rw [map_mul, map_one] at h6 h7
    rw [h5, sum_V_pderiv_ξ, sum_V_slope, ← constHom_C, map_mul]
    linear_combination (-R.ζ * constHom (R.ϑ a)) * h6 - R.ζ * constHom (R.ϑ a) *
      constHom R.r⁻¹ * constHom R.r * h7
  have h5 : R.ζ * ∑ a, constHom (R.ϑ a) * R.jacobian⁻¹ a l =
      ∑ b, constHom (C R.rate * R.r⁻¹ * R.V b) * (R.jacobian * R.jacobian⁻¹) b l := by
    simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, h4, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h5, mul_eq_one_comm.1 R.inv_mul_jacobian]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The coefficient of `ε` times the derivative in the scale, for the derivatives in space. -/
def normal (a : ι) : MvPowerSeries (Option ι) ℂ := ∑ l, R.jacobian⁻¹ a l * R.slope l

theorem isUnit_ζ : IsUnit R.ζ := by
  refine isUnit_iff_constantCoeff.2 ?_
  rw [ζ, map_add, map_mul, ε, constantCoeff_X, zero_mul, add_zero, constantCoeff_C]
  exact R.rate_ne.isUnit

theorem sum_ϑ_normal : ∑ a, constHom (R.ϑ a) * R.normal a = 1 := by
  refine R.isUnit_ζ.mul_left_cancel ?_
  have h1 : R.ζ * ∑ a, constHom (R.ϑ a) * R.normal a =
      ∑ l, (R.ζ * ∑ a, constHom (R.ϑ a) * R.jacobian⁻¹ a l) * R.slope l := by
    simp only [normal, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    exact Finset.sum_comm
  have h2 : ∑ l, constHom (C R.rate * R.r⁻¹ * R.V l) * R.slope l =
      constHom (C R.rate * R.r⁻¹) * ∑ l, constHom (R.V l) * R.slope l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  have h3 := congrArg (constHom (S := ℂ)) R.r_mul_inv
  have h4 := congrArg (constHom (S := ℂ)) R.C_rate_mul_inv
  rw [map_mul, map_one] at h3 h4
  simp only [h1, sum_ϑ_mul_inv]
  rw [h2, sum_V_slope, ← constHom_C, map_mul]
  linear_combination R.ζ * h3 + R.ζ * constHom R.r⁻¹ * constHom R.r * h4

end Rays

end MolecularGround
