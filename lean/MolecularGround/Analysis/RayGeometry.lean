module

public import MolecularGround.Analysis.GradedEquation

/-!
# The operators of the tags as algebraic functions of the position on the ray

The coefficients of the operators of the tags are rational functions of the parameter `w` of the
ray and of the inverse distances. So they make sense in every ring in which `w` and the inverse
distances are given.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

namespace Rays

variable {ι Q Q' : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι) [CommRing Q] [Algebra ℂ Q]
  [CommRing Q'] [Algebra ℂ Q']

/-- Complex series as series with coefficients in `Q`. -/
def lift : MvPowerSeries ι ℂ →+* MvPowerSeries ι Q := map (algebraMap ℂ Q)

variable (w : Q)

/-- The parameter `z = D w + z₀` on the ray. -/
def paramAt : MvPowerSeries ι Q := C (algebraMap ℂ Q R.rate * w) + lift R.z₀

/-- The point on the ray. -/
def pointAt (a : ι) : MvPowerSeries ι Q := lift (R.base a) + C w * lift (R.ϑ a)

/-- The matrix that expresses the derivatives in the directions by those in the coordinates. -/
def matrixAt : Matrix ι ι (MvPowerSeries ι Q) := fun l a =>
  (if l = a then R.paramAt w else 0) + lift (R.r * pderiv l (R.drift a))

/-- The coefficient of the derivative along the ray. -/
def slopeAt (l : ι) : MvPowerSeries ι Q := lift (C R.rate⁻¹) *
  (R.paramAt w * lift (R.V l * R.r⁻¹) - lift (R.r * pderiv l R.z₀))

/-- The operators of the tags at the point `w` of the ray. Here `N` is the inverse matrix, and `H`
are the multipoles. -/
def operatorAt (N : Matrix ι ι (MvPowerSeries ι Q))
    (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι Q)) : RayOperator ι Q where
  gradient a l := N a l * lift R.r
  normal a := ∑ l, N a l * R.slopeAt w l
  halfDiv := lift (C (1 / 2)) * ∑ a, ∑ l, N a l * lift (R.r * pderiv l (R.ϑ a))
  potential p := H (p - 1)

/-! ### Homomorphisms of the coefficients -/

variable (f : Q →ₐ[ℂ] Q')

omit [Fintype ι] [DecidableEq ι] in
theorem map_lift (g : MvPowerSeries ι ℂ) : map (f : Q →+* Q') (lift g) = lift g :=
  (map_map _ _ _).trans (congrArg (fun h => map h g) (RingHom.ext f.commutes))

theorem map_paramAt : map (f : Q →+* Q') (R.paramAt w) = R.paramAt (f w) := by
  rw [paramAt, map_add, map_lift, map_C, RingHom.coe_coe, map_mul, AlgHom.commutes, paramAt]

theorem map_pointAt (a : ι) : map (f : Q →+* Q') (R.pointAt w a) = R.pointAt (f w) a := by
  rw [pointAt, map_add, map_mul, map_lift, map_lift, map_C, pointAt]
  rfl

theorem map_matrixAt : (R.matrixAt w).map (map (f : Q →+* Q')) = R.matrixAt (f w) := by
  ext l a : 2
  rw [Matrix.map_apply, matrixAt, matrixAt, map_add, map_lift, apply_ite (map (f : Q →+* Q')),
    map_paramAt, map_zero]

theorem map_slopeAt (l : ι) : map (f : Q →+* Q') (R.slopeAt w l) = R.slopeAt (f w) l := by
  rw [slopeAt, map_mul, map_sub, map_mul, map_lift, map_lift, map_lift, map_paramAt, slopeAt]

/-! ### The operators far away -/

variable (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ))

omit [DecidableEq ι] in
theorem splitHom_constHom' (g : MvPowerSeries ι ℂ) :
    splitHom (constHom g) = lift (Q := ℂ⸨X⸩) g := by
  rw [splitHom_constHom, lift]
  exact congrArg (fun h => map h g) (RingHom.ext fun c => (algebraMap_laurent c).symm)

/-- The parameter `w = 1/ε`. -/
def farParam : ℂ⸨X⸩ := HahnSeries.single (-1) 1

theorem ε_mul_farParam : HahnSeries.single 1 1 * farParam = (1 : ℂ⸨X⸩) := by
  rw [farParam, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
  rfl

omit [DecidableEq ι] in
theorem splitHom_ε : splitHom (ε : MvPowerSeries (Option ι) ℂ) = C (HahnSeries.single 1 1) :=
  splitHom_X

omit [Fintype ι] [DecidableEq ι] in
theorem C_ε_mul_farParam : (C (HahnSeries.single 1 1) * C farParam : MvPowerSeries ι ℂ⸨X⸩) = 1 := by
  rw [← map_mul, ε_mul_farParam, map_one]

theorem splitHom_ζ : splitHom R.ζ = C (HahnSeries.single 1 1) * R.paramAt farParam := by
  rw [ζ, map_add, map_mul, splitHom_ε, splitHom_constHom', splitHom_C, paramAt, map_mul,
    algebraMap_laurent]
  linear_combination (-C (HahnSeries.C R.rate)) * C_ε_mul_farParam (ι := ι)

theorem splitHom_ξ (a : ι) : splitHom (R.ξ a) =
    C (HahnSeries.single 1 1) * R.pointAt farParam a := by
  rw [ξ, map_add, map_mul, splitHom_ε, splitHom_constHom', splitHom_constHom', pointAt]
  linear_combination (-lift (R.ϑ a)) * C_ε_mul_farParam (ι := ι)

theorem splitHom_jacobian (l a : ι) : splitHom (R.jacobian l a) =
    C (HahnSeries.single 1 1) * R.matrixAt farParam l a := by
  rw [jacobian, map_add, map_mul, splitHom_ε, splitHom_constHom', apply_ite splitHom, map_zero,
    splitHom_ζ, matrixAt, mul_add, mul_ite, mul_zero]

theorem splitHom_slope (l : ι) : splitHom (R.slope l) =
    C (HahnSeries.single 1 1) * R.slopeAt farParam l := by
  rw [slope, ← constHom_C, map_mul splitHom, map_sub, map_mul splitHom, map_mul splitHom,
    splitHom_ζ, splitHom_ε, splitHom_constHom', splitHom_constHom', splitHom_constHom', slopeAt]
  ring

/-- The inverse matrix far away. -/
def farInverse : Matrix ι ι (MvPowerSeries ι ℂ⸨X⸩) :=
  fun a l => C (HahnSeries.single 1 1) * splitHom (R.jacobian⁻¹ a l)

theorem farInverse_mul : R.farInverse * R.matrixAt farParam = 1 := by
  have h := congrArg (fun M => M.map (splitHom (ι := ι) (S := ℂ))) R.inv_mul_jacobian
  refine Matrix.ext fun a b => ?_
  have h1 := congrFun (congrFun h a) b
  rw [Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.map_apply] at h1
  rw [Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (h1.trans ?_)
  · rw [map_mul, splitHom_jacobian, farInverse]
    ring
  · rw [Matrix.one_apply, Matrix.one_apply, apply_ite splitHom, map_one, map_zero]

/-- The derivatives of the point in the directions. -/
theorem matrixAt_eq (l a : ι) : R.matrixAt w l a =
    lift R.r * pderiv l (R.pointAt w a) + lift (R.ϑ a) * R.slopeAt w l := by
  have h1 := congrArg (lift (Q := Q)) (R.r_mul_pderiv_ϑ l a)
  have h2 := congrArg (lift (Q := Q)) R.C_rate_mul_inv
  have h3 : pderiv l (R.pointAt w a) =
      lift (pderiv l (R.base a)) + C w * lift (pderiv l (R.ϑ a)) := by
    rw [pointAt, map_add, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
    simp only [lift, pderiv_map]
  have h4 : (C (algebraMap ℂ Q R.rate) : MvPowerSeries ι Q) = lift (C R.rate) := (map_C _ _).symm
  rw [h3, matrixAt, slopeAt, pderiv_base, paramAt, map_mul C, h4]
  split_ifs at h1 ⊢ <;> simp only [map_mul, map_add, map_sub, map_zero, map_one] at h1 h2 ⊢
  · linear_combination (-lift (C R.rate⁻¹) * lift R.z₀ - C w) * h1 -
      (lift R.z₀ + C w * lift (R.ϑ a) * (lift (R.V l) * lift R.r⁻¹)) * h2
  · linear_combination (-lift (C R.rate⁻¹) * lift R.z₀ - C w) * h1 -
      C w * lift (R.ϑ a) * (lift (R.V l) * lift R.r⁻¹) * h2

/-! ### The operators in two rings -/

theorem isImage_operatorAt {N : Matrix ι ι (MvPowerSeries ι Q)}
    {N' : Matrix ι ι (MvPowerSeries ι Q')} (hN : N.map (map (f : Q →+* Q')) = N')
    {H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι Q)}
    {H' : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι Q')}
    (hH : ∀ h, (H h).map (map (f : Q →+* Q')) = H' h) :
    RayOperator.IsImage f (R.operatorAt w N H) (R.operatorAt (f w) N' H') := by
  have h1 : ∀ a l, map (f : Q →+* Q') (N a l) = N' a l := fun a l => congrFun (congrFun hN a) l
  refine ⟨fun a l => ?_, fun a => ?_, ?_, fun p _ => hH _⟩
  · change map _ (N a l * lift R.r) = N' a l * lift R.r
    rw [map_mul, h1, map_lift]
  · change map _ (∑ l, N a l * R.slopeAt w l) = ∑ l, N' a l * R.slopeAt (f w) l
    simp only [map_sum, map_mul, h1, map_slopeAt]
  · change map _ (lift (C (1 / 2)) * ∑ a, ∑ l, N a l * lift _) = lift (C (1 / 2)) *
      ∑ a, ∑ l, N' a l * lift _
    simp only [map_sum, map_mul, h1, map_lift]

/-- The operators far away are the operators at the point `w = 1/ε`. -/
theorem isImage_operator : RayOperator.IsImage (AlgHom.id ℂ ℂ⸨X⸩)
    (R.operatorAt farParam R.farInverse fun h =>
      MvPolynomial.C (C (HahnSeries.single 1 1) ^ (h + 1)) *
        (H h).map ((splitHom (S := ℂ)).comp (substHom R.ξ))) (R.operator H) := by
  have h1 : ∀ g : MvPowerSeries ι ℂ⸨X⸩, map ((AlgHom.id ℂ ℂ⸨X⸩ : _ →ₐ[ℂ] _) : _ →+* _) g = g :=
    fun g => MvPowerSeries.ext fun κ => rfl
  refine ⟨fun a l => ?_, fun a => ?_, ?_, fun p hp => ?_⟩
  · rw [h1]
    change R.farInverse a l * lift R.r = splitHom (ε * R.jacobian⁻¹ a l * constHom R.r)
    rw [map_mul, map_mul, splitHom_ε, splitHom_constHom', farInverse]
  · rw [h1]
    change ∑ l, R.farInverse a l * R.slopeAt farParam l = splitHom (R.normal a)
    rw [normal, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, splitHom_slope, farInverse]
    ring
  · rw [h1]
    change lift (C (1 / 2)) * ∑ a, ∑ l, R.farInverse a l * lift _ = splitHom (C (1 / 2) * R.div)
    rw [div, map_mul, ← constHom_C, splitHom_constHom', map_sum]
    simp only [map_sum, map_mul splitHom, splitHom_ε, splitHom_constHom', farInverse]
  · have h2 : (map ((AlgHom.id ℂ ℂ⸨X⸩ : _ →ₐ[ℂ] _) : _ →+* _) :
        MvPowerSeries ι ℂ⸨X⸩ →+* MvPowerSeries ι ℂ⸨X⸩) = RingHom.id _ := RingHom.ext h1
    rw [h2, MvPolynomial.map_id]
    change MvPolynomial.C (C (HahnSeries.single 1 1) ^ (p - 1 + 1)) * _ =
      (R.rayMultipole H p).map splitHom
    rw [rayMultipole, map_mul, MvPolynomial.map_C, map_pow splitHom, splitHom_ε,
      MvPolynomial.map_map, Nat.sub_add_cancel hp]

end Rays

end MolecularGround
