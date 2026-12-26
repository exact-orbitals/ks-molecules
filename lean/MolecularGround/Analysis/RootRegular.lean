module

public import MolecularGround.Analysis.RootForm
public import MolecularGround.Analysis.RootTransfer

/-!
# The operators at a root are regular

The coefficients of the derivatives are power series in `σ`, where `w = σ²` is the parameter of the
ray. The coefficient of `∂²/∂w²` vanishes at `w = 0`, where the square of the length of a vector
that depends linearly on the position has a simple root.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

namespace Rays

variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι) [CommRing Q] [Algebra ℂ Q]

/-- The derivative of a coordinate along the ray. -/
def coordDir (u : ι → ℂ) : MvPowerSeries ι ℂ := ∑ a, C (u a) * R.ϑ a

/-- The derivatives in space of a coordinate. -/
theorem sum_inverse_coordAt {w : Q} {N : Matrix ι ι (MvPowerSeries ι Q)} (hN : N * R.matrixAt w = 1)
    (u : ι → ℂ) (a : ι) : ∑ l, N a l * (lift R.r * pderiv l (R.coordAt u w) +
      lift (R.coordDir u) * R.slopeAt w l) = lift (C (u a)) := by
  have h1 : ∀ l, lift R.r * pderiv l (R.coordAt u w) + lift (R.coordDir u) * R.slopeAt w l =
      ∑ b, R.matrixAt w l b * lift (C (u b)) := fun l => by
    have h2 : ∀ b, pderiv l (lift (C (u b)) : MvPowerSeries ι Q) = 0 := fun b => by
      rw [lift, pderiv_map, pderiv_C, map_zero]
    simp only [coordAt, coordDir, map_sum, map_mul lift, Derivation.leibniz, h2, smul_eq_mul,
      mul_zero, add_zero, matrixAt_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ l, N a l * ∑ b, R.matrixAt w l b * lift (C (u b)) =
      ∑ b, (N * R.matrixAt w) a b * lift (C (u b)) := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun l _ => congrArg _ (h1 l), h3, hN]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem coordAt_eq (u : ι → ℂ) (w : Q) :
    R.coordAt u w = lift (R.coordAt u 0) + C w * lift (R.coordDir u) := by
  have h := R.map_coordAt (Algebra.ofId ℂ Q) u 0
  rw [map_zero] at h
  refine Eq.trans ?_ (congrArg (· + _) h.symm)
  simp only [coordAt, coordDir, pointAt, map_zero, zero_mul, add_zero, map_sum, map_mul lift,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The square of the gradient of the parameter of the ray vanishes at a simple root. -/
theorem dvd_sum_normal_sq {w : Q} {N : Matrix ι ι (MvPowerSeries ι Q)}
    (hN : N * R.matrixAt w = 1) {U : Fin 3 → ι → ℂ}
    (hU : ∀ i j, ∑ a, U i a * U j a = if i = j then 1 else 0) (h0 : R.sqAt U (0 : ℂ) = 0)
    (hu : IsUnit (∑ j, R.coordAt (U j) w * lift (R.coordDir (U j)))) :
    C w ∣ ∑ a, (∑ l, N a l * R.slopeAt w l) ^ 2 := by
  let y := fun j => R.coordAt (U j) w
  let β : Fin 3 → MvPowerSeries ι Q := fun j => lift (R.coordAt (U j) 0)
  let θ : Fin 3 → MvPowerSeries ι Q := fun j => lift (R.coordDir (U j))
  let n := fun a => ∑ l, N a l * R.slopeAt w l
  let e := fun l => ∑ j, (β j * pderiv l (θ j) + θ j * pderiv l (β j) +
    C w * (θ j * pderiv l (θ j)))
  let f := fun a => ∑ l, N a l * lift R.r * e l
  have hy : ∀ j, y j = β j + C w * θ j := fun j => R.coordAt_eq (U j) w
  have h1 : ∑ j, β j * β j = 0 := by
    have h := congrArg (lift (Q := Q)) h0
    rw [map_zero, sqAt, map_sum] at h
    exact (Finset.sum_congr rfl fun j _ => by rw [map_pow, pow_two]).trans h
  have h2 : ∀ l, ∑ j, β j * pderiv l (β j) = 0 := fun l => by
    have h : 2 * ∑ j, R.coordAt (U j) (0 : ℂ) * pderiv l (R.coordAt (U j) 0) = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ ((congrArg (pderiv l) h0).trans (map_zero _))
      rw [sqAt, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [pow_two, Derivation.leibniz, smul_eq_mul]
        ring
    have h' : ∑ j, R.coordAt (U j) (0 : ℂ) * pderiv l (R.coordAt (U j) 0) = 0 := by
      linear_combination C (1 / 2) * h -
        (∑ j, R.coordAt (U j) (0 : ℂ) * pderiv l (R.coordAt (U j) 0)) * two_mul_half
    have h'' := congrArg (lift (Q := Q)) h'
    rw [map_sum, map_zero] at h''
    exact (Finset.sum_congr rfl fun j _ => by
      rw [map_mul]
      exact congrArg _ (pderiv_map _ _ _)).trans h''
  have h3 : ∀ l, ∑ j, y j * pderiv l (y j) = C w * e l := fun l => by
    have h : ∀ j, y j * pderiv l (y j) = β j * pderiv l (β j) +
        C w * (β j * pderiv l (θ j) + θ j * pderiv l (β j) + C w * (θ j * pderiv l (θ j))) :=
      fun j => by
        rw [hy, map_add, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
        ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, h2, zero_add, Finset.mul_sum]
  have h4 : ∀ a, ∑ j, y j * lift (C (U j a)) = C w * f a + (∑ j, y j * θ j) * n a := fun a => by
    have h : ∀ j, y j * lift (C (U j a)) = ∑ l, (N a l * lift R.r * (y j * pderiv l (y j)) +
        y j * θ j * (N a l * R.slopeAt w l)) := fun j => by
      rw [← R.sum_inverse_coordAt hN (U j) a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h3, f, n, ← Finset.sum_mul]
    have h' : ∑ l, N a l * lift R.r * (C w * e l) = C w * ∑ l, N a l * lift R.r * e l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h']
  have h5 : ∑ a, (∑ j, y j * lift (C (U j a))) ^ 2 = ∑ j, y j * y j := by
    have h : ∀ i j, ∑ a, lift (C (U i a)) * lift (C (U j a)) =
        (if i = j then 1 else 0 : MvPowerSeries ι Q) := fun i j => by
      simp only [← map_mul, ← map_sum, hU]
      split_ifs <;> simp
    simp only [pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h' : ∀ j, ∑ a, y i * lift (C (U i a)) * (y j * lift (C (U j a))) =
        if i = j then y i * y j else 0 := fun j => by
      rw [← mul_boole, ← h i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [h', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h6 : C w ∣ ∑ j, y j * y j := by
    refine ⟨∑ j, (2 * (β j * θ j) + C w * (θ j * θ j)), ?_⟩
    have h : ∀ j, y j * y j = β j * β j + C w * (2 * (β j * θ j) + C w * (θ j * θ j)) :=
      fun j => by rw [hy]; ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, h1, zero_add, Finset.mul_sum]
  have h7 : (∑ j, y j * θ j) ^ 2 * ∑ a, n a ^ 2 = ∑ j, y j * y j -
      C w * ∑ a, (2 * ((∑ j, y j * lift (C (U j a))) * f a) - C w * f a ^ 2) := by
    rw [← h5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [h4]; ring
  exact (hu.pow 2).dvd_mul_left.1 (h7 ▸ h6.sub (Dvd.intro _ rfl))

/-! ### The squares of the lengths at the root -/

/-- The derivative of the square of a length along the ray, at `w = 0`. -/
def sqDir (U : Fin 3 → ι → ℂ) : MvPowerSeries ι ℂ :=
  2 * ∑ j, R.coordAt (U j) 0 * R.coordDir (U j)

theorem sqAt_eq (U : Fin 3 → ι → ℂ) (w : Q) : R.sqAt U w = lift (R.sqAt U (0 : ℂ)) +
    C w * (lift (R.sqDir U) + C w * lift (∑ j, R.coordDir (U j) ^ 2)) := by
  simp only [sqAt, sqDir, coordAt_eq _ _ w, map_mul, map_sum, map_pow, map_ofNat, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
/-- An inverse square root of a series that does not vanish at the origin is regular. -/
theorem startsAt_of_sq {χ : MvPowerSeries ι ℂ⸨X⸩} {q : MvPowerSeries (Option ι) ℂ}
    (hq : constantCoeff q ≠ 0) (h : χ ^ 2 * splitHom q = 1) : StartsAt 0 χ := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff q)⁻¹ two_pos
  obtain ⟨u, hu, -⟩ := exists_inv_sqrt q (x := x) (by rw [hx, inv_mul_cancel₀ hq])
  have h1 : splitHom u ^ 2 * splitHom q = 1 := by rw [← map_pow, ← map_mul, hu, map_one]
  have h2 : (χ - splitHom u) * (χ + splitHom u) * splitHom q = 0 := by linear_combination h - h1
  have h3 : splitHom q ≠ 0 := right_ne_zero_of_mul_eq_one h
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3) with h4 | h4
  · rw [sub_eq_zero.1 h4]
    exact startsAt_splitHom u
  · rw [eq_neg_of_add_eq_zero_left h4]
    exact (startsAt_splitHom u).neg

omit [DecidableEq ι] in
theorem splitHom_add_sq (b : MvPowerSeries ι ℂ) (g : MvPowerSeries (Option ι) ℂ) :
    splitHom (constHom b + ε ^ 2 * g) = lift b + C rootParam * splitHom g := by
  have h : (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ 2 = rootParam := by
    rw [pow_two, HahnSeries.single_mul_single, one_mul]
    rfl
  rw [map_add, map_mul, map_pow, splitHom_ε, splitHom_constHom', ← map_pow, h]

omit [DecidableEq ι] in
theorem constantCoeff_add_sq (b : MvPowerSeries ι ℂ) (g : MvPowerSeries (Option ι) ℂ) :
    constantCoeff (constHom b + ε ^ 2 * g) = constantCoeff b := by
  rw [map_add, map_mul, map_pow, ε, constantCoeff_X, zero_pow two_ne_zero, zero_mul, add_zero]
  exact constantCoeff_substHom _ _

omit [Fintype ι] [DecidableEq ι] in
theorem startsAt_C_single (m : ℤ) (c : ℂ) :
    StartsAt m (C (HahnSeries.single m c) : MvPowerSeries ι ℂ⸨X⸩) := by
  classical
  intro κ k hk
  rw [coeff_C]
  split_ifs
  · exact HahnSeries.coeff_single_of_ne hk.ne
  · exact HahnSeries.coeff_zero

/-- The inverse of a length that does not vanish at the root. -/
theorem startsAt_inverse {U : Fin 3 → ι → ℂ} {χ : MvPowerSeries ι ℂ⸨X⸩}
    (hχ : χ ^ 2 * R.sqAt U rootParam = 1) (h : constantCoeff (R.sqAt U (0 : ℂ)) ≠ 0) :
    StartsAt 0 χ := by
  refine startsAt_of_sq (q := constHom (R.sqAt U 0) + ε ^ 2 * (constHom (R.sqDir U) +
    ε ^ 2 * constHom (∑ j, R.coordDir (U j) ^ 2))) ?_ ?_
  · rwa [constantCoeff_add_sq]
  · rw [splitHom_add_sq, splitHom_add_sq, splitHom_constHom', ← sqAt_eq, hχ]

/-- The inverse of a length that vanishes at the root. -/
theorem startsAt_inverse_root {U : Fin 3 → ι → ℂ} {χ : MvPowerSeries ι ℂ⸨X⸩}
    (hχ : χ ^ 2 * R.sqAt U rootParam = 1) (h0 : R.sqAt U (0 : ℂ) = 0)
    (h : constantCoeff (R.sqDir U) ≠ 0) : StartsAt (-1) χ ∧
      ((constantCoeff χ).coeff (-1)) ^ 2 * constantCoeff (R.sqDir U) = 1 := by
  have h1 : (C (HahnSeries.single 1 1) * C (HahnSeries.single (-1) 1) : MvPowerSeries ι ℂ⸨X⸩) =
      1 := by
    rw [← map_mul, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    exact map_one _
  let q := constHom (R.sqDir U) + ε ^ 2 * constHom (∑ j, R.coordDir (U j) ^ 2)
  have h2 : (C (HahnSeries.single 1 1) * χ) ^ 2 * splitHom q = 1 := by
    have h3 : C (HahnSeries.single 1 1) ^ 2 = (C rootParam : MvPowerSeries ι ℂ⸨X⸩) := by
      rw [← map_pow, pow_two, HahnSeries.single_mul_single, one_mul]
      rfl
    have h4 := R.sqAt_eq U rootParam
    rw [h0, map_zero, zero_add] at h4
    rw [splitHom_add_sq, splitHom_constHom', mul_pow, h3, ← hχ, h4]
    ring
  have h3 := startsAt_of_sq (by rwa [constantCoeff_add_sq]) h2
  have h4 : χ = C (HahnSeries.single (-1) 1) * (C (HahnSeries.single 1 1) * χ) := by
    linear_combination (-χ) * h1
  have h5 : StartsAt (-1) χ := h4 ▸ ((startsAt_C_single (-1) 1).mul h3).mono (by omega)
  refine ⟨h5, ?_⟩
  have h6 := fun k hk => h5 0 k hk
  rw [coeff_zero_eq_constantCoeff_apply] at h6
  have h7 : ∀ c : ℂ, ∀ k < 0, (algebraMap ℂ ℂ⸨X⸩ c).coeff k = 0 := fun c k hk => by
    rw [algebraMap_laurent]
    exact HahnSeries.coeff_single_of_ne hk.ne
  have h8 : ∀ (f : ℂ⸨X⸩) (k : ℤ), (rootParam * f).coeff (k + 2) = f.coeff k := fun f k =>
    HahnSeries.coeff_single_mul_add.trans (one_mul _)
  have h9 := congrArg constantCoeff (R.sqAt_eq U rootParam)
  rw [h0, map_zero, zero_add, map_mul, constantCoeff_C, map_add, map_mul, constantCoeff_C, lift,
    constantCoeff_map, constantCoeff_map] at h9
  have h10 : ∀ (c c' : ℂ) (k : ℤ), (rootParam * (algebraMap ℂ ℂ⸨X⸩ c + rootParam *
      algebraMap ℂ ℂ⸨X⸩ c')).coeff (k + 2) = (algebraMap ℂ ℂ⸨X⸩ c).coeff k +
        (algebraMap ℂ ℂ⸨X⸩ c').coeff (k - 2) := fun c c' k => by
    rw [h8, HahnSeries.coeff_add, ← h8 (algebraMap ℂ ℂ⸨X⸩ c') (k - 2), sub_add_cancel]
  have h11 := congrArg (fun f => (constantCoeff f).coeff ((-1 + -1) + 2)) hχ
  beta_reduce at h11
  rw [map_mul, map_pow, pow_two, coeff_mul_first (fun k hk => coeff_mul_of_lt h6 h6 hk),
    coeff_mul_first h6 h6, h9, map_one] at h11
  · have h12 := h10 (constantCoeff (R.sqDir U)) (constantCoeff (∑ j, R.coordDir (U j) ^ 2)) 0
    rw [zero_add, h7 _ (0 - 2) (by omega), add_zero, algebraMap_laurent, algebraMap_laurent] at h12
    rw [algebraMap_laurent, algebraMap_laurent, h12] at h11
    rw [pow_two]
    refine Eq.trans ?_ (h11.trans ?_)
    · exact congrArg _ (HahnSeries.coeff_single_same _ _).symm
    · exact HahnSeries.coeff_one.trans (ite_eq_left (by norm_num))
  · intro k hk
    have h12 := h10 (constantCoeff (R.sqDir U)) (constantCoeff (∑ j, R.coordDir (U j) ^ 2)) (k - 2)
    rw [sub_add_cancel, h7 _ (k - 2) (by omega), h7 _ (k - 2 - 2) (by omega), add_zero] at h12
    rw [h9, h12]

/-! ### The derivatives at the root -/

omit [Fintype ι] [DecidableEq ι] in
theorem startsAt_map_seriesHom (f : MvPowerSeries ι (PowerSeries ℂ)) :
    StartsAt 0 (map (seriesHom : _ →+* ℂ⸨X⸩) f) := fun κ k hk => by
  rw [coeff_map]
  exact coeff_seriesHom_of_neg _ hk

variable {k : ℕ} {mol : Molecule} {W : Fin k → Fin 3 → ι → ℂ}
  {χ : Fin k × Fin k → MvPowerSeries ι ℂ⸨X⸩}

/-- The coefficients of the derivatives are power series. -/
theorem isDerivRegular_rootOperator (hdet : IsUnit (R.matrixAt (0 : ℂ)).det) :
    (R.rootOperator mol W χ).IsDerivRegular := by
  obtain ⟨N, -, hN⟩ := R.exists_regular_inverse hdet
  have h := R.isImage_operatorAt (PowerSeries.X ^ 2) seriesHom (N := N) (H := 0) (H' := 0) hN
    fun _ => map_zero (MvPolynomial.map _)
  rw [← rootParam_eq] at h
  exact ⟨fun a l => h.gradient a l ▸ startsAt_map_seriesHom _,
    fun a => h.normal a ▸ startsAt_map_seriesHom _, h.halfDiv ▸ startsAt_map_seriesHom _⟩

/-- The square of the gradient of `w` vanishes at the root. -/
theorem startsAt_sum_normal_sq (hdet : IsUnit (R.matrixAt (0 : ℂ)).det) {U : Fin 3 → ι → ℂ}
    (hU : ∀ i j, ∑ a, U i a * U j a = if i = j then 1 else 0) (h0 : R.sqAt U (0 : ℂ) = 0)
    (h1 : constantCoeff (R.sqDir U) ≠ 0) :
    StartsAt 2 (∑ a, (R.rootOperator mol W χ).normal a ^ 2) := by
  obtain ⟨N, hN', hN⟩ := R.exists_regular_inverse hdet
  have h := R.isImage_operatorAt (PowerSeries.X ^ 2) seriesHom (N := N) (H := 0) (H' := 0) hN
    fun _ => map_zero (MvPolynomial.map _)
  rw [← rootParam_eq] at h
  have hu : IsUnit (∑ j, R.coordAt (U j) (PowerSeries.X ^ 2 : PowerSeries ℂ) *
      lift (R.coordDir (U j))) := by
    let ev : PowerSeries ℂ →ₐ[ℂ] ℂ :=
      { PowerSeries.constantCoeff with commutes' := fun c => PowerSeries.constantCoeff_C c }
    have h3 : ev (PowerSeries.X ^ 2) = 0 := by
      have h4 : ev PowerSeries.X = 0 := PowerSeries.constantCoeff_X
      rw [map_pow, h4, zero_pow two_ne_zero]
    refine isUnit_iff_constantCoeff.2 (PowerSeries.isUnit_iff_constantCoeff.2
      (isUnit_iff_ne_zero.2 fun h2 => h1 ?_))
    have h4 : constantCoeff (map (ev : PowerSeries ℂ →+* ℂ)
        (∑ j, R.coordAt (U j) (PowerSeries.X ^ 2) * lift (R.coordDir (U j)))) = 0 :=
      (constantCoeff_map (ev : PowerSeries ℂ →+* ℂ) _).trans h2
    simp only [map_sum (map (ev : PowerSeries ℂ →+* ℂ)), map_mul (map (ev : PowerSeries ℂ →+* ℂ)),
      map_coordAt, h3, map_lift] at h4
    rw [sqDir, map_mul]
    exact mul_eq_zero_of_right _ h4
  obtain ⟨q, hq⟩ := R.dvd_sum_normal_sq hN' hU h0 hu
  have h2 : ∑ a, (R.rootOperator mol W χ).normal a ^ 2 =
      C (HahnSeries.single 2 1) * map (seriesHom : _ →+* ℂ⸨X⸩) q := by
    have h3 := congrArg (map (seriesHom : _ →+* ℂ⸨X⸩)) hq
    rw [map_mul, map_C, RingHom.coe_coe, ← rootParam_eq, map_sum] at h3
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h3
    rw [map_pow]
    exact congrArg (· ^ 2) (h.normal a).symm
  rw [h2]
  exact ((startsAt_C_single 2 1).mul (startsAt_map_seriesHom q)).mono (by omega)

end Rays

end MolecularGround
