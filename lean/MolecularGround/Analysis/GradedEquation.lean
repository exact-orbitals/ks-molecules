module

public import MolecularGround.Analysis.SeriesSum
public import MolecularGround.Analysis.SeriesSplit

/-!
# The equation order by order

The coefficients of `λ⁻ⁿ` of a formal solution satisfy a system of equations. The operators in it
have coefficients in a ring `K`, and the series have coefficients in a `K`-algebra with a map `D`
that is the derivative along the ray (`IsGradedSolution`).
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

theorem mulMap_one : mulMap 1 = LinearMap.id := LinearMap.ext fun f =>
  Subtype.ext (funext fun y => by
    change MvPolynomial.eval _ 1 * f.1 y = f.1 y
    rw [map_one, one_mul])

theorem polyAct_C {A : Type*} [CommRing A] (c : A) (Φ : Module.Dual ℂ expDecaying → A)
    (ψ : Module.Dual ℂ expDecaying) : polyAct mulMap (MvPolynomial.C c) Φ ψ = c * Φ ψ := by
  rw [polyAct_eq_sum (s := {0}), Finset.sum_singleton, MvPolynomial.coeff_zero_C]
  · congr 2
    exact (congrArg (ψ ∘ₗ ·) mulMap_one).trans (LinearMap.comp_id ψ)
  · intro m hm
    rw [MvPolynomial.coeff_C, ite_eq_right fun h => hm (Finset.mem_singleton.2 h.symm)]

/-- The coefficients of the operators of the tags in the coordinates of the rays: of the partial
derivatives in space, of their part along the ray, half of the divergence of the rays, and the
multipoles. -/
structure RayOperator (ι K : Type*) [CommRing K] where
  gradient : ι → ι → MvPowerSeries ι K
  normal : ι → MvPowerSeries ι K
  halfDiv : MvPowerSeries ι K
  potential : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι K)

section Operator

variable {ι K A : Type*} [Fintype ι] [CommRing K] [Algebra ℂ K] [CommRing A]

namespace RayOperator

variable (O : RayOperator ι K) (j : K →+* A) (D : A →+ A)

/-- A partial derivative in space. -/
def space (a : ι) (F : MvPowerSeries ι A) : MvPowerSeries ι A :=
  ∑ l, map j (O.gradient a l) * pderiv l F + map j (O.normal a) * coeffMap D F

/-- The operators of the tags, applied to the series `Φ`, in the order `n`, with the multipoles up
to the order `N`. -/
def source (Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι A) (N : ℕ) (n : ℤ)
    (ψ : Module.Dual ℂ expDecaying) : MvPowerSeries ι A :=
  coeffMap D (Φ (n - 1) ψ) + map j O.halfDiv * Φ (n - 1) ψ -
    C (j (algebraMap ℂ K (1 / 2))) * ∑ a, O.space j D a (O.space j D a (Φ (n - 2) ψ)) +
    ∑ p ∈ Finset.Icc 1 N, polyAct mulMap ((O.potential p).map (map j)) (Φ (n - p)) ψ

/-- The series `Φ n` solve the equation of the tags order by order. They are linear in the
functional `ψ`, and they vanish at the origin. -/
structure IsGradedSolution (P S : expDecaying →ₗ[ℂ] expDecaying)
    (Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι A) : Prop where
  add : ∀ n ψ ψ', Φ n (ψ + ψ') = Φ n ψ + Φ n ψ'
  smul : ∀ n (c : ℂ) ψ, Φ n (c • ψ) = C (j (algebraMap ℂ K c)) * Φ n ψ
  negative : ∀ n < 0, ∀ ψ, Φ n ψ = 0
  equation : ∀ (n : ℕ) ψ, Φ n ψ - Φ n (ψ ∘ₗ P) + O.source j D Φ n n (ψ ∘ₗ (P + S)) = 0
  origin : ∀ n, Φ n (evalFun 0) = 0

variable {O j D}

theorem source_sub (Φ Φ' : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι A) (N : ℕ) (n : ℤ)
    (ψ : Module.Dual ℂ expDecaying) : O.source j D (fun n ψ => Φ n ψ - Φ' n ψ) N n ψ =
      O.source j D Φ N n ψ - O.source j D Φ' N n ψ := by
  have h : ∀ a F G, O.space j D a (F - G) = O.space j D a F - O.space j D a G := fun a F G => by
    simp only [space, map_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [source, h, map_sub, mul_sub, Finset.sum_sub_distrib, polyAct]
  ring

/-- The coefficients of the operators `O'` are the images of those of `O`. -/
structure IsImage {K' : Type*} [CommRing K'] [Algebra ℂ K'] (f : K →ₐ[ℂ] K') (O : RayOperator ι K)
    (O' : RayOperator ι K') : Prop where
  gradient : ∀ a l, map (f : K →+* K') (O.gradient a l) = O'.gradient a l
  normal : ∀ a, map (f : K →+* K') (O.normal a) = O'.normal a
  halfDiv : map (f : K →+* K') O.halfDiv = O'.halfDiv
  potential : ∀ p ≥ 1, (O.potential p).map (map (f : K →+* K')) = O'.potential p

theorem IsImage.isGradedSolution_iff {K' : Type*} [CommRing K'] [Algebra ℂ K'] {f : K →ₐ[ℂ] K'}
    {O : RayOperator ι K} {O' : RayOperator ι K'} (h : IsImage f O O') {j : K' →+* A} {D : A →+ A}
    {P S : expDecaying →ₗ[ℂ] expDecaying} {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι A} :
    O.IsGradedSolution (j.comp f) D P S Φ ↔ O'.IsGradedSolution j D P S Φ := by
  have h1 : ∀ g : MvPowerSeries ι K, map (j.comp f) g = map j (map (f : K →+* K') g) := fun g =>
    (map_map _ _ _).symm
  have h2 : ∀ c : ℂ, (j.comp f) (algebraMap ℂ K c) = j (algebraMap ℂ K' c) := fun c =>
    congrArg j (f.commutes c)
  have h3 : ∀ a F, O.space (j.comp f) D a F = O'.space j D a F := fun a F => by
    simp only [space, h1, h.gradient, h.normal]
  have h4 : ∀ N n ψ, O.source (j.comp f) D Φ N n ψ = O'.source j D Φ N n ψ := fun N n ψ => by
    simp only [source, h1, h2, h3, h.halfDiv]
    refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    rw [← h.potential p (Finset.mem_Icc.1 hp).1, MvPolynomial.map_map]
    exact congrArg (fun g => polyAct mulMap (MvPolynomial.map g _) _ _) (RingHom.ext h1)
  constructor
  · exact fun H => ⟨H.add, fun n c ψ => h2 c ▸ H.smul n c ψ, H.negative, fun n ψ =>
      h4 _ _ _ ▸ H.equation n ψ, H.origin⟩
  · exact fun H => ⟨H.add, fun n c ψ => (h2 c).symm ▸ H.smul n c ψ, H.negative, fun n ψ =>
      (h4 _ _ _).symm ▸ H.equation n ψ, H.origin⟩

/-- The operator applied to `Φ (n - 1)`, and the other terms, with `Φ (n - 2), Φ (n - 3), …`. -/
theorem source_split {c₁ : MvPowerSeries ι K} (hc : O.potential 1 = MvPolynomial.C c₁)
    (Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι A) {N : ℕ} (hN : 1 ≤ N) (n : ℤ)
    (ψ : Module.Dual ℂ expDecaying) : O.source j D Φ N n ψ =
      coeffMap D (Φ (n - 1) ψ) + map j (O.halfDiv + c₁) * Φ (n - 1) ψ +
        (∑ p ∈ (Finset.Icc 1 N).erase 1,
          polyAct mulMap ((O.potential p).map (map j)) (Φ (n - p)) ψ -
            C (j (algebraMap ℂ K (1 / 2))) * ∑ a, O.space j D a (O.space j D a (Φ (n - 2) ψ))) := by
  rw [source, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.2 ⟨le_rfl, hN⟩), hc, MvPolynomial.map_C,
    polyAct_C, Nat.cast_one, map_add]
  ring

/-- Only finitely many multipoles contribute if the orders begin at zero. -/
theorem source_eq {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι A}
    (h : ∀ n < 0, ∀ ψ, Φ n ψ = 0) {n N : ℕ} (hN : n ≤ N) (ψ : Module.Dual ℂ expDecaying) :
    O.source j D Φ N n ψ = O.source j D Φ n n ψ := by
  refine congrArg _ (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN) fun p hp hp' => ?_).symm
  rw [Finset.mem_Icc] at hp hp'
  exact Finset.sum_eq_zero fun m _ => by rw [h _ (by omega), mul_zero]

end RayOperator

end Operator

/-! ### Operators that raise the exponent of `ε` -/

section Raises

variable {ι K S : Type*} [Fintype ι] [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra ℂ S]

omit [Fintype ι] in
theorem startsAt_half (j : K →+* S⸨X⸩) :
    StartsAt 0 (C (j (algebraMap ℂ K (1 / 2))) : MvPowerSeries ι S⸨X⸩) := by
  classical
  have h1 : (2 : ℂ) • j (algebraMap ℂ K (1 / 2)) = 1 := by
    rw [← map_one j, ← map_one (algebraMap ℂ K), show (1 : ℂ) = 1 / 2 + 1 / 2 by norm_num, map_add,
      map_add, two_smul]
    norm_num
  intro κ k hk
  rw [coeff_C]
  split_ifs
  · have h2 := congrArg (fun f => f.coeff k) h1
    beta_reduce at h2
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_one, ite_eq_right hk.ne] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · exact HahnSeries.coeff_zero

namespace RayOperator

/-- The operators are regular at `ε = 0`, and the terms of the order `p` have a factor `εᵖ`. -/
structure IsRegular (O : RayOperator ι K) (j : K →+* S⸨X⸩) (D : S⸨X⸩ →+ S⸨X⸩) : Prop where
  gradient : ∀ a l, StartsAt 1 (map j (O.gradient a l))
  normal : ∀ a, StartsAt 0 (map j (O.normal a))
  halfDiv : StartsAt 1 (map j O.halfDiv)
  potential : ∀ (p : ℕ) m, StartsAt p (((O.potential p).map (map j)).coeff m)
  deriv : ∀ m f, (∀ k < m, f.coeff k = 0) → ∀ k < m + 1, (D f).coeff k = 0

variable {O : RayOperator ι K} {j : K →+* S⸨X⸩} {D : S⸨X⸩ →+ S⸨X⸩} (h : O.IsRegular j D) {m : ℤ}
include h

omit [Fintype ι] [Algebra ℂ K] [Algebra ℂ S] in
theorem IsRegular.startsAt_coeffMap {F : MvPowerSeries ι S⸨X⸩} (hF : StartsAt m F) :
    StartsAt (m + 1) (coeffMap D F) := fun κ => h.deriv m _ (hF κ)

omit [Algebra ℂ K] [Algebra ℂ S] in
theorem IsRegular.startsAt_space {F : MvPowerSeries ι S⸨X⸩} (hF : StartsAt m F) (a : ι) :
    StartsAt (m + 1) (O.space j D a F) := by
  refine (StartsAt.sum fun l _ => ?_).add ?_
  · rw [add_comm]
    exact (h.gradient a l).mul (hF.pderiv l)
  · rw [← zero_add (m + 1)]
    exact (h.normal a).mul (h.startsAt_coeffMap hF)

omit [Fintype ι] [Algebra ℂ K] [Algebra ℂ S] in
theorem IsRegular.startsAt_polyAct {F : Module.Dual ℂ expDecaying → MvPowerSeries ι S⸨X⸩}
    (hF : ∀ ψ, StartsAt m (F ψ)) (p : ℕ) (ψ : Module.Dual ℂ expDecaying) :
    StartsAt (p + m) (polyAct mulMap ((O.potential p).map (map j)) F ψ) :=
  StartsAt.sum fun x _ => (h.potential p x).mul (hF _)

theorem IsRegular.startsAt_source {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι S⸨X⸩} {n : ℤ}
    (hF : ∀ n' < n, ∀ ψ, StartsAt m (Φ n' ψ)) (N : ℕ) (ψ : Module.Dual ℂ expDecaying) :
    StartsAt (m + 1) (O.source j D Φ N n ψ) := by
  have h1 := hF (n - 1) (by omega) ψ
  refine (((h.startsAt_coeffMap h1).add ?_).sub ?_).add (StartsAt.sum fun p hp => ?_)
  · rw [add_comm]
    exact h.halfDiv.mul h1
  · rw [← zero_add (m + 1)]
    exact (startsAt_half j).mul (StartsAt.sum fun a _ =>
      (h.startsAt_space (h.startsAt_space (hF (n - 2) (by omega) ψ) a) a).mono (by omega))
  · have hp' := (Finset.mem_Icc.1 hp).1
    exact (h.startsAt_polyAct (hF (n - p) (by omega)) p ψ).mono (by omega)

end RayOperator

end Raises

/-! ### The coefficients of the powers of `λ` -/

variable {ι : Type*} [Fintype ι]

/-- Complex Laurent series as series with coefficients in `ℂ[ℓ]`. -/
def polyMap : ℂ⸨X⸩ →+* (Polynomial ℂ)⸨X⸩ := laurentMap Polynomial.C

/-- The coefficient of `λ⁻ⁿ`, as a series in `η`. -/
def part (n : ℤ) : MvPowerSeries (Option ι) PhaseRing →+
    MvPowerSeries ι (Polynomial ℂ)⸨X⸩ :=
  (splitHom : _ →+* _).toAddMonoidHom.comp
    (mapCoeff ((PhaseRing.grade n).restrictScalars ℂ)).toAddMonoidHom

theorem part_apply (n : ℤ) (F : MvPowerSeries (Option ι) PhaseRing) :
    part n F = splitHom (mapCoeff ((PhaseRing.grade n).restrictScalars ℂ) F) := rfl

theorem mapCoeff_map_mul {σ R S S' : Type*} [CommRing R] [CommRing S] [Algebra ℂ S] [CommRing S']
    [Algebra ℂ S'] {δ : S →ₗ[ℂ] S'} {φ : R →+* S} {φ' : R →+* S'}
    (h : ∀ a b, δ (φ a * b) = φ' a * δ b) (f : MvPowerSeries σ R) (F : MvPowerSeries σ S) :
    mapCoeff δ (map φ f * F) = map φ' f * mapCoeff δ F := by
  classical
  ext κ : 1
  rw [coeff_mapCoeff, coeff_mul, map_sum, coeff_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [coeff_map, h, coeff_map, coeff_mapCoeff]

theorem part_inclusion_mul (n : ℤ) (f : MvPowerSeries (Option ι) ℂ)
    (F : MvPowerSeries (Option ι) PhaseRing) :
    part n (inclusion f * F) = map polyMap (splitHom f) * part n F := by
  have h : mapCoeff ((PhaseRing.grade n).restrictScalars ℂ) (inclusion f * F) =
      map Polynomial.C f * mapCoeff ((PhaseRing.grade n).restrictScalars ℂ) F :=
    mapCoeff_map_mul (φ := algebraMap ℂ PhaseRing) (fun a b => by
      rw [← Algebra.smul_def, map_smul, Polynomial.smul_eq_C_mul]) f F
  rw [part_apply, h, map_mul, polyMap, map_laurentMap_splitHom, part_apply]

theorem part_lamC_mul (n m : ℤ) (F : MvPowerSeries (Option ι) PhaseRing) :
    part n (Rays.lamC m * F) = part (n + m) F := by
  rw [part_apply, part_apply]
  congr 1
  ext κ : 1
  rw [coeff_mapCoeff, coeff_mapCoeff, Rays.lamC, coeff_C_mul]
  exact PhaseRing.grade_lam_mul n m _

theorem part_pderiv (n : ℤ) (l : ι) (F : MvPowerSeries (Option ι) PhaseRing) :
    part n (pderiv (some l) F) = pderiv l (part n F) := by
  rw [part_apply, part_apply, pderiv_splitHom, pderiv_mapCoeff]

/-- The derivative along the ray far away, for the exponent `γ`. -/
def farDeriv (γ : ℂ) : (Polynomial ℂ)⸨X⸩ →+ (Polynomial ℂ)⸨X⸩ :=
  (shiftDeriv logDerivation (-1) 1).toAddMonoidHom -
    AddMonoidHom.mulLeft (polyMap (HahnSeries.single 1 γ))

omit [Fintype ι] in
theorem coeffMap_farDeriv (γ : ℂ) (F : MvPowerSeries ι (Polynomial ℂ)⸨X⸩) :
    coeffMap (farDeriv γ) F = C (HahnSeries.single 1 1) *
      coeffMap (eulerMap logDerivation (-1)).toAddMonoidHom F -
        C (polyMap (HahnSeries.single 1 γ)) * F := by
  ext κ : 1
  rw [map_sub, coeff_C_mul, coeff_C_mul]
  rfl

theorem part_scaleDeriv (γ : ℂ) (n : ℤ) (F : MvPowerSeries (Option ι) PhaseRing) :
    part n (inclusion Rays.ε * (scaleDeriv F - inclusion (C γ) * F)) =
      coeffMap (farDeriv γ) (part n F) := by
  have h1 : mapCoeff ((PhaseRing.grade n).restrictScalars ℂ)
      (mapCoeff PhaseRing.logDeriv.toLinearMap F) =
      mapCoeff logDerivation.toLinearMap (mapCoeff ((PhaseRing.grade n).restrictScalars ℂ) F) := by
    ext κ : 1
    exact PhaseRing.grade_logDeriv n _
  have h2 : (X none : MvPowerSeries (Option ι) PhaseRing) = inclusion (X none) := (map_X _ _).symm
  have h3 : part n (scaleDeriv F) =
      coeffMap (eulerMap logDerivation (-1)).toAddMonoidHom (part n F) := by
    rw [scaleDeriv_apply, map_sub, h2, part_inclusion_mul, part_apply, h1, part_apply,
      part_apply n F, coeffMap_eulerMap_splitHom, map_add, sub_eq_add_neg, polyMap,
      map_laurentMap_splitHom, map_X, ← pderiv_mapCoeff, ← map_mul, ← map_neg]
    congr 2
    rw [map_neg, map_one, map_neg, map_one, neg_one_mul]
  have h4 : map polyMap (splitHom (X none : MvPowerSeries (Option ι) ℂ)) =
      C (HahnSeries.single 1 1) := by
    rw [polyMap, map_laurentMap_splitHom, map_X, splitHom_X]
  rw [mul_sub, map_sub, Rays.ε, part_inclusion_mul, h3, h4, coeffMap_farDeriv, ← mul_assoc,
    ← map_mul, part_inclusion_mul]
  congr 2
  rw [map_mul, map_mul, h4, splitHom_C, map_C, ← map_mul]
  congr 1
  have h5 : (HahnSeries.single 1 1 : (Polynomial ℂ)⸨X⸩) = polyMap (HahnSeries.single 1 1) := by
    refine HahnSeries.ext (funext fun k => ?_)
    rw [polyMap, coeff_laurentMap, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs
    exacts [(map_one _).symm, (map_zero _).symm]
  rw [h5, ← map_mul]
  congr 1
  exact (HahnSeries.single_mul_single).trans (by rw [add_zero, one_mul])

/-! ### The operators in the coordinates of the rays -/

theorem algebraMap_laurent (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c :=
  (HahnSeries.algebraMap_apply' ℤ c).trans (HahnSeries.ofPowerSeries_C c)

namespace Rays

variable [DecidableEq ι] (R : Rays ι)

/-- The coefficients of the operators of the tags, Laurent series in `ε`. -/
def operator (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)) : RayOperator ι ℂ⸨X⸩ where
  gradient a l := splitHom (ε * R.jacobian⁻¹ a l * constHom R.r)
  normal a := splitHom (R.normal a)
  halfDiv := splitHom (C (1 / 2) * R.div)
  potential p := (R.rayMultipole H p).map splitHom

variable (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)) (γ : ℂ) (n : ℤ)

theorem part_twist (a : ι) (F : MvPowerSeries (Option ι) PhaseRing) :
    part n (R.twist γ a F) = (R.operator H).space polyMap (farDeriv γ) a (part n F) := by
  have h : R.twist γ a F = ∑ l, inclusion (ε * R.jacobian⁻¹ a l * constHom R.r) *
      pderiv (some l) F + inclusion (R.normal a) *
        (inclusion ε * (scaleDeriv F - inclusion (C γ) * F)) := by
    rw [twist, grad_apply, normal]
    simp only [map_sum, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_sub]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring
  rw [h, map_add, map_sum, RayOperator.space, part_inclusion_mul, part_scaleDeriv]
  simp only [part_inclusion_mul, part_pderiv, operator]

theorem part_rayKinetic (F : MvPowerSeries (Option ι) PhaseRing) :
    part n (R.rayKinetic γ F) = coeffMap (farDeriv γ) (part (n - 1) F) +
      map polyMap (R.operator H).halfDiv * part (n - 1) F -
        C (polyMap (algebraMap ℂ ℂ⸨X⸩ (1 / 2))) * ∑ a, (R.operator H).space polyMap (farDeriv γ) a
          ((R.operator H).space polyMap (farDeriv γ) a (part (n - 2) F)) := by
  rw [rayKinetic, map_sub, part_lamC_mul, mul_assoc (lamC (-2)), part_lamC_mul, map_add,
    part_scaleDeriv, part_inclusion_mul, part_inclusion_mul, map_sum, splitHom_C, map_C,
    algebraMap_laurent, ← sub_eq_add_neg, ← sub_eq_add_neg]
  simp only [part_twist R H]
  rfl

theorem part_multipole (p : ℕ)
    (F : Module.Dual ℂ expDecaying → MvPowerSeries (Option ι) PhaseRing)
    (ψ : Module.Dual ℂ expDecaying) :
    part n (lamC (-p) *
      polyAct mulMap ((R.rayMultipole H p).map (inclusion : _ →ₐ[ℂ] _).toRingHom) F ψ) =
      polyAct mulMap (((R.operator H).potential p).map (map polyMap)) (fun ψ => part (n - p) (F ψ))
        ψ := by
  rw [part_lamC_mul, ← sub_eq_add_neg]
  refine (map_polyAct_map (g' := (map polyMap).comp splitHom) (part_inclusion_mul (n - p)) _ _
    _).trans ?_
  rw [operator, MvPolynomial.map_map]

end Rays

end MolecularGround
