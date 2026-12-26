module

public import MolecularGround.Analysis.RootRegular

/-!
# The complex root on each ray

On the ray in the direction `V(η)` the position of one tag is `z P + Q`, up to a factor. Its square
has two roots `z`, which are power series in `η` (`exists_root`). At a root that is not real the
position on the ray and the direction are local coordinates (`isUnit_det_matrixAt`).
-/

open MvPowerSeries
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround

namespace Rays

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι)

/-- The same rays with another point `z` on each ray. -/
def withPoint (z : MvPowerSeries ι ℂ) (hz : R.euler z = 0) : Rays ι :=
  { R with z₀ := z, radial_z₀ := (R.euler_apply z).symm.trans hz }

/-- The coordinate of the displacement of the ray. -/
def coordDrift (u : ι → ℂ) : MvPowerSeries ι ℂ := ∑ a, C (u a) * R.drift a

theorem coordAt_zero (u : ι → ℂ) :
    R.coordAt u (0 : ℂ) = C R.rate⁻¹ * R.z₀ * R.coordDir u + R.coordDrift u := by
  have h : ∀ g : MvPowerSeries ι ℂ, lift (Q := ℂ) g = g := fun g => congrFun (congrArg _ map_id) g
  simp only [coordAt, pointAt, h, map_zero, zero_mul, add_zero, base, coordDir, coordDrift,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem euler_drift (a : ι) : R.euler (R.drift a) = 0 := by
  have h := (R.withPoint 0 (map_zero _)).euler_base a
  have h1 : (R.withPoint 0 (map_zero _)).base a = R.drift a := by
    change C R.rate⁻¹ * 0 * R.ϑ a + R.drift a = _
    rw [mul_zero, zero_mul, zero_add]
  rwa [h1] at h

theorem euler_coordDir (u : ι → ℂ) : R.euler (R.coordDir u) = 0 := by
  simp only [coordDir, map_sum, Derivation.leibniz, euler_ϑ, euler_C, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem euler_coordDrift (u : ι → ℂ) : R.euler (R.coordDrift u) = 0 := by
  simp only [coordDrift, map_sum, Derivation.leibniz, euler_drift, euler_C, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem sum_sq_add {A : Type*} [CommRing A] (y : A) (p q : Fin 3 → A) :
    ∑ j, (y * p j + q j) ^ 2 = y ^ 2 * ∑ j, p j ^ 2 + 2 * y * ∑ j, q j * p j + ∑ j, q j ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_add_mul {A : Type*} [CommRing A] (y : A) (p q : Fin 3 → A) :
    ∑ j, (y * p j + q j) * p j = y * ∑ j, p j ^ 2 + ∑ j, q j * p j := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The root on each ray.** The square of the length of a vector that depends linearly on the
position has a root on each ray, for each root at `η = 0` that is simple. -/
theorem exists_root (U : Fin 3 → ι → ℂ) {x : ℂ}
    (h0 : ∑ j, (x * constantCoeff (R.coordDir (U j)) + constantCoeff (R.coordDrift (U j))) ^ 2 = 0)
    (h1 : ∑ j, (x * constantCoeff (R.coordDir (U j)) + constantCoeff (R.coordDrift (U j))) *
      constantCoeff (R.coordDir (U j)) ≠ 0)
    (h2 : ∑ j, constantCoeff (R.coordDir (U j)) ^ 2 ≠ 0) :
    ∃ (z : MvPowerSeries ι ℂ) (hz : R.euler z = 0), constantCoeff z = R.rate * x ∧
      (R.withPoint z hz).sqAt U (0 : ℂ) = 0 := by
  let a := ∑ j, R.coordDir (U j) ^ 2
  let b := ∑ j, R.coordDrift (U j) * R.coordDir (U j)
  let c := ∑ j, R.coordDrift (U j) ^ 2
  have ha0 : constantCoeff a = ∑ j, constantCoeff (R.coordDir (U j)) ^ 2 := by
    simp only [a, map_sum, map_pow]
  have hb0 : constantCoeff b =
      ∑ j, constantCoeff (R.coordDrift (U j)) * constantCoeff (R.coordDir (U j)) := by
    simp only [b, map_sum, map_mul]
  have hc0 : constantCoeff c = ∑ j, constantCoeff (R.coordDrift (U j)) ^ 2 := by
    simp only [c, map_sum, map_pow]
  rw [sum_sq_add, ← ha0, ← hb0, ← hc0] at h0
  rw [sum_add_mul, ← ha0, ← hb0] at h1
  rw [← ha0] at h2
  have ha : R.euler a = 0 := by
    simp only [a, map_sum, pow_two, Derivation.leibniz, euler_coordDir, smul_zero, add_zero,
      Finset.sum_const_zero]
  have hb : R.euler b = 0 := by
    simp only [b, map_sum, Derivation.leibniz, euler_coordDir, euler_coordDrift, smul_zero,
      add_zero, Finset.sum_const_zero]
  have hc : R.euler c = 0 := by
    simp only [c, map_sum, pow_two, Derivation.leibniz, euler_coordDrift, smul_zero, add_zero,
      Finset.sum_const_zero]
  -- the square root of the discriminant
  let q₀ := x * constantCoeff a + constantCoeff b
  obtain ⟨χ, hχ, hχ0⟩ := exists_inv_sqrt (b ^ 2 - a * c) (x := q₀⁻¹) (by
    have h : constantCoeff (b ^ 2 - a * c) = q₀ ^ 2 := by
      rw [map_sub, map_pow, map_mul]
      linear_combination -constantCoeff a * h0
    rw [h, ← mul_pow, inv_mul_cancel₀ h1, one_pow])
  have hD : R.euler (b ^ 2 - a * c) = 0 := by
    simp only [map_sub, pow_two, Derivation.leibniz, ha, hb, hc, smul_zero, add_zero, sub_zero]
  have hχ' : R.euler χ = 0 := by
    have h := congrArg R.euler hχ
    rw [Derivation.leibniz, hD, smul_zero, zero_add, pow_two χ, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, Derivation.map_one_eq_zero] at h
    have h' : (2 : MvPowerSeries ι ℂ) * R.euler χ = 0 := by
      linear_combination χ * h - 2 * R.euler χ * hχ
    linear_combination C (1 / 2) * h' - R.euler χ * two_mul_half
  let q := χ * (b ^ 2 - a * c)
  have hq : q ^ 2 = b ^ 2 - a * c := by linear_combination (b ^ 2 - a * c) * hχ
  have hq0 : constantCoeff q = q₀ := by
    have h := congrArg constantCoeff hχ
    rw [map_mul, map_pow, hχ0, map_one] at h
    rw [map_mul, hχ0]
    linear_combination q₀ * h - q₀⁻¹ * constantCoeff (b ^ 2 - a * c) * mul_inv_cancel₀ h1
  have ha1 : a * a⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ h2
  let y := (q - b) * a⁻¹
  have hy : y ^ 2 * a + 2 * y * b + c = 0 := by
    linear_combination a⁻¹ * hq + ((q - b) ^ 2 * a⁻¹ - c) * ha1
  have hya : y * a + b = q := by linear_combination (q - b) * ha1
  have hy0 : constantCoeff y = x := by
    have h := congrArg constantCoeff hya
    rw [map_add, map_mul, hq0] at h
    exact mul_right_cancel₀ h2 (by linear_combination h)
  have hz : R.euler (C R.rate * y) = 0 := by
    have h := congrArg R.euler hya
    have h' : R.euler q = 0 := by rw [Derivation.leibniz, hD, hχ', smul_zero, smul_zero, add_zero]
    rw [map_add, Derivation.leibniz, ha, hb, h', smul_zero, zero_add, add_zero, smul_eq_mul] at h
    rw [Derivation.leibniz, euler_C, smul_zero, add_zero, smul_eq_mul]
    linear_combination C R.rate * a⁻¹ * h - C R.rate * R.euler y * ha1
  have hcoord : ∀ u, (R.withPoint (C R.rate * y) hz).coordAt u (0 : ℂ) =
      y * R.coordDir u + R.coordDrift u := fun u => by
    refine (coordAt_zero _ u).trans ?_
    change C R.rate⁻¹ * (C R.rate * y) * R.coordDir u + R.coordDrift u = _
    linear_combination y * R.coordDir u * R.C_rate_mul_inv
  refine ⟨_, hz, by rw [map_mul, constantCoeff_C, hy0], ?_⟩
  simp only [sqAt, hcoord, sum_sq_add]
  exact hy

/-- **Coordinates near the root.** At a point of the ray that is not real, the derivatives of the
position in the direction and along the ray are independent, when the directions and the phase are
real. -/
theorem isUnit_det_matrixAt (hD : conj R.rate = R.rate)
    (hV : ∀ a, conj (constantCoeff (R.V a)) = constantCoeff (R.V a))
    (h2 : ∀ l a, conj (constantCoeff (pderiv l (pderiv a R.κ))) =
      constantCoeff (pderiv l (pderiv a R.κ)))
    (hz : conj (constantCoeff R.z₀) ≠ constantCoeff R.z₀) : IsUnit (R.matrixAt (0 : ℂ)).det := by
  let D := R.rate
  let z := constantCoeff R.z₀
  let v := fun a => constantCoeff (R.V a)
  let g := fun a => constantCoeff (pderiv a R.κ)
  let H := fun l a => constantCoeff (pderiv l (pderiv a R.κ))
  have hD0 : D * D⁻¹ = 1 := mul_inv_cancel₀ R.rate_ne
  have hentry : ∀ l a, constantCoeff (R.matrixAt (0 : ℂ) l a) =
      (if l = a then z else 0) + (v l * D⁻¹ * g a + D * H l a) := fun l a => by
    have h : ∀ g : MvPowerSeries ι ℂ, lift (Q := ℂ) g = g := fun g =>
      congrFun (congrArg _ map_id) g
    rw [matrixAt, paramAt, h, h, mul_zero, map_zero, zero_add, drift, mul_assoc,
      Derivation.leibniz, pderiv_C, smul_zero, add_zero, Derivation.leibniz, pderiv_r]
    simp only [map_add, map_mul, smul_eq_mul, apply_ite constantCoeff, map_zero, constantCoeff_C,
      R.r_zero, MvPowerSeries.constantCoeff_inv]
    change _ + D * (D⁻¹ * (D * H l a + g a * (v l * D⁻¹))) = _
    linear_combination (D * H l a + g a * (v l * D⁻¹)) * hD0
  have hvv : ∑ l, v l * v l = D * D := by
    have h := congrArg constantCoeff R.r_sq
    simpa only [map_sum, map_mul, R.r_zero] using h
  have hgH : ∀ a, ∑ l, v l * H l a = -g a := fun a => by
    have h := congrArg constantCoeff (congrArg (pderiv a) R.radial_κ)
    simp only [map_sum, Derivation.leibniz, R.pderiv_V, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_add, map_mul,
      map_zero] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [pderiv_comm]
  rw [isUnit_iff_constantCoeff, RingHom.map_det, isUnit_iff_ne_zero, RingHom.mapMatrix_apply, Ne,
    ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨x, hx0, hx⟩
  let p := ∑ a, g a * x a
  have h3 : ∀ l, z * x l + v l * D⁻¹ * p + D * ∑ a, H l a * x a = 0 := fun l => by
    have h := congrFun hx l
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hentry, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc,
      ← Finset.mul_sum, Pi.zero_apply] at h
    linear_combination h
  -- `x` is perpendicular to the direction
  have hvx : ∑ l, v l * x l = 0 := by
    have h4 : ∑ l, v l * (z * x l + v l * D⁻¹ * p + D * ∑ a, H l a * x a) =
        z * ∑ l, v l * x l + D⁻¹ * p * ∑ l, v l * v l + D * ∑ a, (∑ l, v l * H l a) * x a := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
    have h5 : ∑ a, (∑ l, v l * H l a) * x a = -p := by
      simp only [hgH, neg_mul, Finset.sum_neg_distrib, p]
    rw [Finset.sum_eq_zero fun l _ => by rw [h3, mul_zero], hvv, h5] at h4
    have hz0 : z ≠ 0 := fun h => hz (by change conj z = z; rw [h, map_zero])
    exact (mul_eq_zero.1 (by linear_combination -h4 - D * p * hD0)).resolve_left hz0
  have hvx' : ∑ l, conj (x l) * v l = 0 := by
    rw [← map_zero (starRingEnd ℂ), ← hvx, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hV, mul_comm]
  -- the quadratic form
  let S := ∑ l, ∑ a, conj (x l) * H l a * x a
  have hS : conj S = S := by
    simp only [S, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h2]
    rw [pderiv_comm]
    ring
  let n := ∑ l, conj (x l) * x l
  have hn : conj n = n := by
    simp only [n, map_sum, map_mul, Complex.conj_conj, mul_comm]
  have h4 : z * n + D * S = 0 := by
    have h5 : ∑ l, conj (x l) * (z * x l + v l * D⁻¹ * p + D * ∑ a, H l a * x a) =
        z * n + (∑ l, conj (x l) * v l) * (D⁻¹ * p) + D * S := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, n, S]
      congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_eq_zero fun l _ => by rw [h3, mul_zero], hvx'] at h5
    linear_combination -h5
  have h5 : (conj z - z) * n = 0 := by
    have h := congrArg conj h4
    rw [map_add, map_mul, map_mul, hS, hn, hD, map_zero] at h
    linear_combination h - h4
  have h6 : n = 0 := (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hz)
  refine hx0 (funext fun l => ?_)
  have h7 : ∑ l, ‖x l‖ ^ 2 = 0 := by
    have h : (∑ l, (‖x l‖ ^ 2 : ℝ) : ℂ) = n :=
      Finset.sum_congr rfl fun l _ => by rw [Complex.conj_mul']; norm_cast
    rw [h6] at h
    exact_mod_cast h
  have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => by positivity).1 h7 l (Finset.mem_univ l)
  simpa using h8

end Rays

end MolecularGround
