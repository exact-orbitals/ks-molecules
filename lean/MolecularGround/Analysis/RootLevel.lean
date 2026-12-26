module

public import MolecularGround.Analysis.TagOrder

/-!
# The level series at a root

The solution near a root, for tags that are rotated by a number `t`, solves the equation of a level
series. Its operators do not depend on `t`, and the first one is the operator at the root.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*}

/-! ### The value at a number `t` -/

/-- The value of a Laurent polynomial at `t`. -/
def tagValue (t : ℂˣ) : TagRing ι →ₐ[ℂ] MvPowerSeries ι ℂ⸨X⸩ :=
  (AddMonoidAlgebra.lift (MvPowerSeries ι ℂ⸨X⸩) (MvPowerSeries ι ℂ⸨X⸩) ℤ
    ((Units.coeHom _).comp (zpowersHom _ (Units.map
      (algebraMap ℂ (MvPowerSeries ι ℂ⸨X⸩)).toMonoidHom t)))).restrictScalars ℂ

theorem tagValue_eq (t : ℂˣ) (f : TagRing ι) {s : Finset ℤ} (hs : ∀ r ∉ s, tCoeff r f = 0) :
    tagValue t f = ∑ r ∈ s, C (algebraMap ℂ ℂ⸨X⸩ ((t : ℂ) ^ r)) * tCoeff r f := by
  have h1 : ∀ r : ℤ, (((Units.coeHom _).comp (zpowersHom _ (Units.map
      (algebraMap ℂ (MvPowerSeries ι ℂ⸨X⸩)).toMonoidHom t))) (Multiplicative.ofAdd r) :
        MvPowerSeries ι ℂ⸨X⸩) = C (algebraMap ℂ ℂ⸨X⸩ ((t : ℂ) ^ r)) := fun r => by
    change ((Units.map (algebraMap ℂ (MvPowerSeries ι ℂ⸨X⸩)).toMonoidHom t ^ r :
      (MvPowerSeries ι ℂ⸨X⸩)ˣ) : MvPowerSeries ι ℂ⸨X⸩) = _
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]
    exact MvPowerSeries.algebraMap_apply
  have h2 : tagValue t f = (AddMonoidAlgebra.coeff f).sum fun r g =>
      C (algebraMap ℂ ℂ⸨X⸩ ((t : ℂ) ^ r)) * g := by
    refine (AddMonoidAlgebra.lift_apply _ _).trans (Finsupp.sum_congr fun r _ => ?_)
    rw [h1, smul_eq_mul, mul_comm]
  rw [h2]
  refine Finset.sum_subset (fun r hr => by_contra fun h => Finsupp.mem_support_iff.1 hr (hs r h))
    fun r _ hr => ?_
  exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.1 hr)

/-- A Laurent monomial. -/
def tMonomial (r : ℤ) (f : MvPowerSeries ι ℂ⸨X⸩) : TagRing ι := AddMonoidAlgebra.single r f

theorem tCoeff_tMonomial (r r' : ℤ) (f : MvPowerSeries ι ℂ⸨X⸩) :
    tCoeff r' (tMonomial r f) = if r = r' then f else 0 :=
  Finsupp.single_apply

theorem tagValue_tMonomial (t : ℂˣ) (r : ℤ) (f : MvPowerSeries ι ℂ⸨X⸩) :
    tagValue t (tMonomial r f) = C (algebraMap ℂ ℂ⸨X⸩ ((t : ℂ) ^ r)) * f := by
  rw [tagValue_eq (s := {r}), Finset.sum_singleton, tCoeff_tMonomial, ite_eq_left rfl]
  intro r' hr'
  rw [tCoeff_tMonomial, ite_eq_right fun h => hr' (Finset.mem_singleton.2 h.symm)]

/-- The coefficient of `t^r` of a polynomial. -/
def tPoly (r : ℤ) : MvPolynomial (Fin 3) (TagRing ι) →+
    MvPolynomial (Fin 3) (MvPowerSeries ι ℂ⸨X⸩) where
  toFun Q := AddMonoidAlgebra.ofCoeff
    ((AddMonoidAlgebra.coeff Q).mapRange (tCoeff r) (map_zero _))
  map_zero' := MvPolynomial.ext _ _ fun _ => map_zero (tCoeff (ι := ι) r)
  map_add' _ _ := MvPolynomial.ext _ _ fun _ => map_add (tCoeff r) _ _

theorem coeff_tPoly (Q : MvPolynomial (Fin 3) (TagRing ι)) (r : ℤ) (m : Fin 3 →₀ ℕ) :
    (tPoly r Q).coeff m = tCoeff r (Q.coeff m) := rfl

theorem map_tagValue [Fintype ι] {a b c : ℤ} {Q : MvPolynomial (Fin 3) (TagRing ι)}
    (hQ : PolyOrder a b c Q) (t : ℂˣ) {N : ℤ} (hN : a ≤ N) :
    Q.map (RingHomClass.toRingHom (tagValue t)) = ∑ r ∈ Finset.Icc (-N) N,
      MvPolynomial.C (C (algebraMap ℂ ℂ⸨X⸩ ((t : ℂ) ^ r))) * tPoly r Q := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_map, RingHom.coe_coe, tagValue_eq (s := Finset.Icc (-N) N),
    MvPolynomial.coeff_sum]
  · exact Finset.sum_congr rfl fun r _ => by rw [MvPolynomial.coeff_C_mul, coeff_tPoly]
  · intro r hr
    by_contra h
    obtain ⟨κ, p, h1⟩ := termCoeff_ne_zero h
    have h2 := (hQ m r κ p h1).1
    exact hr (Finset.mem_Icc.2 (abs_le.1 (h2.trans hN)))

/-! ### Rotated tags -/

namespace Rays

variable [Fintype ι] [DecidableEq ι] (R : Rays ι)

/-- The coordinates of a vector to which a matrix is applied. -/
def matCoord (B : Matrix (Fin 3) (Fin 3) ℂ) (U : Fin 3 → ι → ℂ) : Fin 3 → ι → ℂ :=
  fun j a => ∑ i, B j i * U i a

/-- The matrix `B₋₁ t⁻¹ + B₀ + B₁ t`. -/
def tMatrix (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ r ∈ Finset.Icc (-1) 1, t ^ r • B r

variable {Q : Type*} [CommRing Q] [Algebra ℂ Q]

theorem coordAt_matCoord (B : Matrix (Fin 3) (Fin 3) ℂ) (U : Fin 3 → ι → ℂ) (j : Fin 3) (w : Q) :
    R.coordAt (matCoord B U j) w =
      ∑ i, C (algebraMap ℂ Q (B j i)) * R.coordAt (U i) w := by
  simp only [coordAt, matCoord, map_sum, map_mul, lift, map_C, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

theorem sqAt_matCoord {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B.transpose * B = 1)
    (U : Fin 3 → ι → ℂ) (w : Q) : R.sqAt (matCoord B U) w = R.sqAt U w := by
  let b : Fin 3 → Fin 3 → MvPowerSeries ι Q := fun j i => C (algebraMap ℂ Q (B j i))
  have h1 : ∀ i i', ∑ j, b j i * b j i' = if i = i' then 1 else 0 := fun i i' => by
    have h := congrFun (congrFun hB i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Matrix.transpose_apply] at h
    simp only [b, ← map_mul, ← map_sum, h]
    split_ifs <;> simp
  have h2 : ∀ j, R.coordAt (matCoord B U j) w ^ 2 =
      ∑ i, ∑ i', b j i * b j i' * (R.coordAt (U i) w * R.coordAt (U i') w) := fun j => by
    rw [coordAt_matCoord, pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  rw [sqAt, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, pow_two]

/-- The coordinates as Laurent polynomials in `t`. -/
def tCoord (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ) (U : Fin 3 → ι → ℂ) (j : Fin 3) : TagRing ι :=
  ∑ r ∈ Finset.Icc (-1) 1, tMonomial r (R.coordAt (matCoord (B r) U j) rootParam)

theorem tagValue_tCoord (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ) (U : Fin 3 → ι → ℂ) (j : Fin 3)
    (t : ℂˣ) : tagValue t (R.tCoord B U j) = R.coordAt (matCoord (tMatrix B t) U j) rootParam := by
  simp only [tCoord, map_sum, tagValue_tMonomial, coordAt_matCoord, tMatrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem tCoeff_tCoord (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ) (U : Fin 3 → ι → ℂ) (j : Fin 3) (r : ℤ) :
    tCoeff r (R.tCoord B U j) =
      if r ∈ Finset.Icc (-1) 1 then R.coordAt (matCoord (B r) U j) rootParam else 0 := by
  simp only [tCoord, map_sum, tCoeff_tMonomial, Finset.sum_ite_eq']

/-- The powers of `σ` in a coordinate. -/
theorem termCoeff_coordAt (u : ι → ℂ) (κ : ι →₀ ℕ) (p : ℤ) :
    termCoeff κ p (R.coordAt u rootParam) = (if p = 0 then coeff κ (R.coordAt u (0 : ℂ)) else 0) +
      if p = 2 then coeff κ (R.coordDir u) else 0 := by
  have h1 : ∀ (g : MvPowerSeries ι ℂ) (p : ℤ),
      termCoeff κ p (lift g) = if p = 0 then coeff κ g else 0 := fun g p => by
    change (coeff κ (map (algebraMap ℂ ℂ⸨X⸩) g)).coeff p = _
    rw [coeff_map, algebraMap_laurent, HahnSeries.C_apply, HahnSeries.coeff_single]
    congr
  have h2 : termCoeff κ p (C rootParam * lift (R.coordDir u)) =
      termCoeff κ (p - 2) (lift (R.coordDir u)) := by
    change (coeff κ (C rootParam * lift (R.coordDir u))).coeff p = _
    rw [coeff_C_mul, ← sub_add_cancel p 2]
    refine (HahnSeries.coeff_single_mul_add.trans (one_mul _)).trans ?_
    rw [sub_add_cancel]
    rfl
  rw [coordAt_eq, map_add, h1, h2, h1]
  simp only [sub_eq_zero]

theorem hasDegrees_tCoord (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ) (U : Fin 3 → ι → ℂ) (j : Fin 3) :
    HasDegrees 1 0 1 (R.tCoord B U j) := fun r κ p h => by
  rw [tCoeff_tCoord] at h
  split_ifs at h with hr
  · rw [termCoeff_coordAt] at h
    have h1 : p = 0 ∨ p = 2 := by
      by_contra! h'
      exact h (by rw [ite_eq_right h'.1, ite_eq_right h'.2, add_zero])
    have h2 := Finset.mem_Icc.1 hr
    exact ⟨abs_le.2 h2, by omega, by omega⟩
  · exact absurd (map_zero _) h

/-- At the origin and at `w = 0` only the first power of `t` occurs. -/
theorem hasDegrees_tCoord_root {B : ℤ → Matrix (Fin 3) (Fin 3) ℂ} {U : Fin 3 → ι → ℂ}
    (h : ∀ r ∈ Finset.Icc (-1 : ℤ) 0, ∀ j,
      constantCoeff (R.coordAt (matCoord (B r) U j) (0 : ℂ)) = 0)
    (j : Fin 3) : HasDegrees 1 0 (-1) (R.tCoord B U j) := fun r κ p h' => by
  have h1 := R.hasDegrees_tCoord B U j r κ p h'
  refine ⟨h1.1, h1.2.1, ?_⟩
  by_cases h2 : κ = 0
  · subst h2
    rw [tCoeff_tCoord, ite_eq_left (Finset.mem_Icc.2 (abs_le.1 h1.1)), termCoeff_coordAt] at h'
    by_cases h3 : p = 0
    · by_cases h4 : r ≤ 0
      · subst h3
        refine absurd ?_ h'
        rw [ite_eq_left rfl, ite_eq_right (by decide), add_zero, coeff_zero_eq_constantCoeff_apply]
        exact h r (Finset.mem_Icc.2 ⟨(abs_le.1 h1.1).1, h4⟩) j
      · omega
    · have h4 : p = 2 := by
        by_contra h5
        exact h' (by rw [ite_eq_right h3, ite_eq_right h5, add_zero])
      have h5 := (abs_le.1 h1.1).1
      omega
  · have h3 : 0 < ∑ l, κ l := by
      by_contra! h3
      exact h2 (Finsupp.ext fun l => (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 h3)) l
        (Finset.mem_univ l))
    have h5 := (abs_le.1 h1.1).1
    omega

theorem topCoeff_tCoord (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ) (U : Fin 3 → ι → ℂ) (j : Fin 3) :
    topCoeff 1 0 (R.tCoord B U j) = constantCoeff (R.coordAt (matCoord (B 1) U j) (0 : ℂ)) := by
  refine (congrArg (termCoeff 0 (-0)) ((R.tCoeff_tCoord B U j 1).trans
    (ite_eq_left (by decide)))).trans ?_
  rw [termCoeff_coordAt, ite_eq_left neg_zero, ite_eq_right (by decide), add_zero,
    coeff_zero_eq_constantCoeff_apply]

end Rays

/-! ### The inverse distances -/

variable [Fintype ι]

theorem hasDegrees_tMonomial {f : MvPowerSeries ι ℂ⸨X⸩} {e : ℤ} (hf : StartsAt (-e) f) :
    HasDegrees 0 e e (tMonomial 0 f) := fun r κ p h => by
  rw [tCoeff_tMonomial] at h
  split_ifs at h with hr
  · subst hr
    have h1 : -e ≤ p := not_lt.1 fun h1 => h (hf κ p h1)
    exact ⟨abs_zero.le, h1, by omega⟩
  · exact absurd (map_zero _) h

omit [Fintype ι] in
theorem topCoeff_tMonomial (f : MvPowerSeries ι ℂ⸨X⸩) :
    topCoeff 0 1 (tMonomial 0 f) = (constantCoeff f).coeff (-1) :=
  congrArg (termCoeff 0 (-1)) ((tCoeff_tMonomial 0 0 f).trans (ite_eq_left rfl))

omit [Fintype ι] in
theorem tagValue_tMonomial_zero (t : ℂˣ) (f : MvPowerSeries ι ℂ⸨X⸩) :
    tagValue t (tMonomial 0 f) = f := by
  rw [tagValue_tMonomial, zpow_zero, map_one, map_one, one_mul]

/-! ### The operator at the root -/

namespace RayOperator

open LevelForm

variable {d : ℕ} {O : RayOperator (Fin d) ℂ⸨X⸩}
  {K : ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)}

theorem rootForm_congr {O O' : RayOperator (Fin d) ℂ⸨X⸩} (h1 : O.gradient = O'.gradient)
    (h2 : O.normal = O'.normal) (h3 : O.halfDiv = O'.halfDiv)
    (K : ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)) :
    O.rootForm K = O'.rootForm K := by
  obtain ⟨G, n, g, H⟩ := O
  obtain ⟨G', n', g', H'⟩ := O'
  obtain rfl : G = G' := h1
  obtain rfl : n = n' := h2
  obtain rfl : g = g' := h3
  rfl

theorem rootForm_zero (g : ℕ) (r : ℤ) :
    O.rootForm K 0 0 g r = constTerm 1 O.halfDiv g r + K g r := by
  have h1 : ∀ v : Option (Fin d), raySymbol v ≠ 0 := fun v h => by
    cases v with
    | none => exact one_ne_zero (congrArg Prod.fst h)
    | some l => exact one_ne_zero (Finsupp.single_eq_zero.1 (congrArg Prod.snd h))
  have h2 : ∀ (s : ℕ × (Fin d →₀ ℕ)) K', s ≠ 0 → LevelForm.single s K' 0 0 = 0 := fun s K' hs =>
    ite_eq_right fun h => hs h.symm
  have h3 : ∀ K' : ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩),
      LevelForm.single (d := d) 0 K' 0 0 = K' := fun K' => ite_eq_left rfl
  have h4 : ∀ s : Option (Fin d) × Option (Fin d), raySymbol s.1 + raySymbol s.2 ≠ 0 := fun s h =>
    h1 s.1 (add_eq_zero.1 h).1
  simp only [rootForm, Pi.add_apply, Finset.sum_apply, h2 _ _ (h1 _), h2 _ _ (h4 _), h3,
    Finset.sum_const_zero, zero_add]

/-- The operator of the first order at the root. -/
theorem isRootOperator {T : Finset (ℕ × (Fin d →₀ ℕ))} (hc : (O.rootForm K).IsBounded T)
    (hO : StartsAt 0 O.halfDiv) {mol : Molecule} {ζ : Fin 3 → ℂ} {z : ℂ}
    (hK : ∀ (h : ℕ) m, termCoeff 0 (-(2 * h + 1)) ((K (h + 1) h).coeff m) =
      (MvPolynomial.C (z * ((h.centralBinom : ℂ) / 4 ^ h)) *
        ((∑ j, MvPolynomial.C (ζ j) * MvPolynomial.X j) ^ h - MvPolynomial.C
          (∑ a, (mol.charge a : ℂ) * (∑ j, ζ j * (mol.position a j : ℂ)) ^ h))).coeff m) (J : ℕ) :
    IsRootOperator mol ζ z ((O.rootForm K).toOperator J 1) := by
  intro x hx
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le h1
    refine MvPolynomial.ext _ _ fun m => ?_
    have h5 : (((1 : ℕ) - x.sPower) / 2 + x.sOrder : ℤ).toNat = h + 1 := by omega
    rw [LevelForm.toOperator, ite_eq_left, coeff_pick, h5, h3, h4, hx, hh, h2, hh]
    · have h6 : termCoeff 0 (-(2 * h + 1)) ((constTerm 1 O.halfDiv (h + 1) h).coeff m) = 0 := by
        rw [constTerm]
        split_ifs with h7
        · rw [MvPolynomial.coeff_C]
          split_ifs
          · exact hO 0 _ (by omega)
          · exact map_zero _
        · exact map_zero (termCoeff 0 _)
      have h7 : (-1 - 2 * (h : ℤ)) = -(2 * h + 1) := by ring
      rw [h7, Int.toNat_natCast, ← hK, ← zero_add (termCoeff _ _ _), ← h6,
        ← map_add]
      exact congrArg (fun Q : MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩) =>
        termCoeff 0 (-(2 * h + 1)) (Q.coeff m)) (rootForm_zero (h + 1) h)
    · rw [hx, h2]
      exact ⟨by simp, 1 + x.tPower, by push_cast; ring⟩
  · by_contra h1
    obtain ⟨g, h2, h3, h4, -, -, h5, -⟩ := hc.exists_order h1
    obtain ⟨h6, h7⟩ := h5 rfl
    have h8 := abs_lt.1 h3
    rw [hx] at h4
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, mul_zero,
      add_zero] at h4
    refine h ⟨by omega, by omega, h6, h7⟩

end RayOperator

/-! ### The level series -/

namespace Rays

variable {d k : ℕ} (R : Rays (Fin d))

/-- The multipoles, sorted by the powers of `t`. -/
def tMultipole (mol : Molecule) (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ)
    (W : Fin k → Fin 3 → Fin d → ℂ) (χ : Fin k × Fin k → MvPowerSeries (Fin d) ℂ⸨X⸩) (h : ℕ) :
    MvPolynomial (Fin 3) (TagRing (Fin d)) :=
  tagPoly mol (fun i => tMonomial 0 (χ (i, i))) (fun i j => tMonomial 0 (χ (i, j)))
    (fun i => R.tCoord B (W i)) h

theorem map_tMultipole (mol : Molecule) (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ)
    (W : Fin k → Fin 3 → Fin d → ℂ) (χ : Fin k × Fin k → MvPowerSeries (Fin d) ℂ⸨X⸩) (h : ℕ)
    (t : ℂˣ) : (R.tMultipole mol B W χ h).map (tagValue t : TagRing (Fin d) →ₐ[ℂ] _) =
      R.multipoleAt mol (fun i => matCoord (tMatrix B t) (W i)) rootParam χ h := by
  rw [tMultipole, map_tagPoly]
  simp only [tagValue_tMonomial_zero, tagValue_tCoord]
  rfl

/-- The square of the length of one tag vanishes at `w = 0`, and those of the other tags and of
their differences do not. -/
structure IsSimpleRoot (W : Fin k → Fin 3 → Fin d → ℂ) (i₀ : Fin k) : Prop where
  orthonormal : ∀ i j, ∑ a, W i₀ i a * W i₀ j a = if i = j then 1 else 0
  root : R.sqAt (W i₀) (0 : ℂ) = 0
  simple : constantCoeff (R.sqDir (W i₀)) ≠ 0
  other : ∀ i ≠ i₀, constantCoeff (R.sqAt (W i) (0 : ℂ)) ≠ 0
  pair : ∀ i j, i < j → constantCoeff (R.sqAt (W i - W j) (0 : ℂ)) ≠ 0

variable {R} {W : Fin k → Fin 3 → Fin d → ℂ} {i₀ : Fin k}
  {χ : Fin k × Fin k → MvPowerSeries (Fin d) ℂ⸨X⸩} {B : ℤ → Matrix (Fin 3) (Fin 3) ℂ}

/-- At a simple root only a simple zero of the square of a length is possible. -/
theorem IsSimpleRoot.not_dvd_sqPoly (hW : R.IsSimpleRoot W i₀) (p : Fin k × Fin k) :
    ¬ Polynomial.X ^ 2 ∣ R.sqPoly (pairCoord W p) := by
  have h : ∀ U : Fin 3 → Fin d → ℂ, Polynomial.X ^ 2 ∣ R.sqPoly U →
      constantCoeff (R.sqAt U (0 : ℂ)) = 0 ∧ constantCoeff (R.sqDir U) = 0 := fun U hU => by
    have h1 : ∀ g : MvPowerSeries (Fin d) ℂ,
        constantCoeff (lift (Q := Polynomial ℂ) g) = Polynomial.C (constantCoeff g) := fun g =>
      constantCoeff_map _ _
    rw [sqPoly, sqAt_eq, map_add, map_mul, map_add, map_mul, constantCoeff_C, h1, h1, h1,
      Polynomial.X_pow_dvd_iff] at hU
    exact ⟨by simpa using hU 0 (by omega), by simpa using hU 1 (by omega)⟩
  intro hp
  have h1 := h _ hp
  rw [pairCoord] at h1
  split_ifs at h1 with h2
  · by_cases h3 : p.1 = i₀
    · exact hW.simple (h3 ▸ h1.2)
    · exact hW.other _ h3 h1.1
  · rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact hW.pair _ _ h3 h1.1
    · refine hW.pair _ _ h3 (Eq.trans (congrArg _ ?_) h1.1)
      refine Finset.sum_congr rfl fun j _ => ?_
      have h4 : R.coordAt ((W p.2 - W p.1) j) (0 : ℂ) = -R.coordAt ((W p.1 - W p.2) j) 0 := by
        simp only [coordAt, ← Finset.sum_neg_distrib, ← neg_mul, ← map_neg, Pi.sub_apply, neg_sub]
      rw [h4, neg_sq]

theorem pairCoord_matCoord (B : Matrix (Fin 3) (Fin 3) ℂ) (W : Fin k → Fin 3 → Fin d → ℂ)
    (p : Fin k × Fin k) :
    pairCoord (fun i => matCoord B (W i)) p = matCoord B (pairCoord W p) := by
  rw [pairCoord, pairCoord]
  split_ifs
  · rfl
  · ext j a
    simp only [Pi.sub_apply, matCoord, mul_sub, Finset.sum_sub_distrib]

/-- The bounds of the multipoles at a simple root. -/
theorem IsSimpleRoot.polyOrder (hW : R.IsSimpleRoot W i₀)
    (hχ : ∀ p, χ p ^ 2 * R.sqAt (pairCoord W p) rootParam = 1)
    (hB : ∀ r ∈ Finset.Icc (-1 : ℤ) 0, ∀ j,
      constantCoeff (R.coordAt (matCoord (B r) (W i₀) j) (0 : ℂ)) = 0) (mol : Molecule) (h : ℕ) :
    PolyOrder h (2 * h + 1) (h + 1) (R.tMultipole mol B W χ h) ∧
      topPoly h (2 * h + 1) (R.tMultipole mol B W χ h) =
        MvPolynomial.C ((constantCoeff (χ (i₀, i₀))).coeff (-1) *
          ((h.centralBinom : ℂ) / 4 ^ h)) *
        ((∑ j, MvPolynomial.C (2 * (constantCoeff (χ (i₀, i₀))).coeff (-1) ^ 2 *
            constantCoeff (R.coordAt (matCoord (B 1) (W i₀) j) (0 : ℂ))) * MvPolynomial.X j) ^ h -
          MvPolynomial.C (∑ a, (mol.charge a : ℂ) *
            (∑ j, 2 * (constantCoeff (χ (i₀, i₀))).coeff (-1) ^ 2 *
              constantCoeff (R.coordAt (matCoord (B 1) (W i₀) j) (0 : ℂ)) *
                (mol.position a j : ℂ)) ^ h)) := by
  have h0 : ∀ i, χ (i, i) ^ 2 * R.sqAt (W i) rootParam = 1 := fun i => by
    have h1 := hχ (i, i)
    rwa [pairCoord, ite_eq_left rfl] at h1
  have h1 := hasDegrees_tMonomial (R.startsAt_inverse_root (h0 i₀) hW.root hW.simple).1
  have h2 := R.hasDegrees_tCoord_root hB
  have h3 : ∀ i ≠ i₀, HasDegrees 0 0 0 (tMonomial 0 (χ (i, i))) := fun i hi =>
    hasDegrees_tMonomial (R.startsAt_inverse (h0 i) (hW.other i hi))
  have h4 : ∀ i j, i < j → HasDegrees 0 0 0 (tMonomial 0 (χ (i, j))) := fun i j hij => by
    have h5 := hχ (i, j)
    rw [pairCoord, ite_eq_right hij.ne] at h5
    exact hasDegrees_tMonomial (R.startsAt_inverse h5 (hW.pair i j hij))
  refine ⟨polyOrder_tagPoly mol h1 h2 h3 (fun i _ => R.hasDegrees_tCoord B (W i)) h4 h, ?_⟩
  refine (topPoly_tagPoly mol h1 h2 h3 (fun i _ => R.hasDegrees_tCoord B (W i)) h4 h).trans ?_
  simp only [topCoeff_tMonomial, topCoeff_tCoord]

variable (R) in
/-- The coefficient of `λ⁻ᵍ tʳ` in the multipoles. -/
def rootMultipole (mol : Molecule) (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ)
    (W : Fin k → Fin 3 → Fin d → ℂ) (χ : Fin k × Fin k → MvPowerSeries (Fin d) ℂ⸨X⸩) (g : ℕ)
    (r : ℤ) : MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩) :=
  if g = 0 then 0 else tPoly r (R.tMultipole mol B W χ (g - 1))

variable (R) in
/-- The operators at the root. They do not depend on the rotation. -/
def rootLevel (mol : Molecule) (B : ℤ → Matrix (Fin 3) (Fin 3) ℂ)
    (W : Fin k → Fin 3 → Fin d → ℂ) (χ : Fin k × Fin k → MvPowerSeries (Fin d) ℂ⸨X⸩) :
    LevelForm d :=
  (R.rootOperator mol W χ).rootForm (R.rootMultipole mol B W χ)

theorem rootForm_rotated (mol : Molecule) (W' : Fin k → Fin 3 → Fin d → ℂ)
    (K : ℕ → ℤ → MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)) :
    (R.rootOperator mol W' χ).rootForm K = (R.rootOperator mol W χ).rootForm K := by
  have h1 : ∀ W', (R.rootOperator mol W' χ).gradient =
      fun a l => (R.matrixAt rootParam)⁻¹ a l * lift R.r := fun _ => rfl
  have h2 : ∀ W', (R.rootOperator mol W' χ).normal =
      fun a => ∑ l, (R.matrixAt rootParam)⁻¹ a l * R.slopeAt rootParam l := fun _ => rfl
  have h3 : ∀ W', (R.rootOperator mol W' χ).halfDiv = lift (C (1 / 2)) *
      ∑ a, ∑ l, (R.matrixAt rootParam)⁻¹ a l * lift (R.r * pderiv l (R.ϑ a)) := fun _ => rfl
  exact RayOperator.rootForm_congr ((h1 _).trans (h1 _).symm) ((h2 _).trans (h2 _).symm)
    ((h3 _).trans (h3 _).symm) K

section Level

variable (hW : R.IsSimpleRoot W i₀) (hχ : ∀ p, χ p ^ 2 * R.sqAt (pairCoord W p) rootParam = 1)
  (hB : ∀ r ∈ Finset.Icc (-1 : ℤ) 0, ∀ j,
    constantCoeff (R.coordAt (matCoord (B r) (W i₀) j) (0 : ℂ)) = 0) (mol : Molecule)
include hW hχ hB

theorem IsSimpleRoot.order_rootMultipole {g : ℕ} {r : ℤ} {m : Fin 3 →₀ ℕ} {κ : Fin d →₀ ℕ} {p : ℤ}
    (h : termCoeff κ p ((R.rootMultipole mol B W χ g r).coeff m) ≠ 0) :
    |r| < g ∧ 1 - 2 * (g : ℤ) ≤ p ∧ -(g : ℤ) ≤ r + p + 2 * (∑ l, κ l : ℕ) := by
  rw [rootMultipole] at h
  split_ifs at h with hg
  · exact absurd (map_zero _) h
  · have h1 := (hW.polyOrder hχ hB mol (g - 1)).1 m r κ p h
    omega

/-- The operators have the exponents of a level series. -/
theorem IsSimpleRoot.isBounded (hdet : IsUnit (R.matrixAt (0 : ℂ)).det) :
    (R.rootLevel mol B W χ).IsBounded (RayOperator.rootSupport d) := by
  have h1 : ∀ {Q : MvPolynomial (Fin 3) (MvPowerSeries (Fin d) ℂ⸨X⸩)}, Q ≠ 0 →
      ∃ m κ p, termCoeff κ p (Q.coeff m) ≠ 0 := fun hQ => by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hQ
    exact ⟨m, termCoeff_ne_zero hm⟩
  refine RayOperator.isBounded_rootForm (R.isDerivRegular_rootOperator hdet)
    (R.startsAt_sum_normal_sq hdet hW.orthonormal hW.root hW.simple) (fun g r h => ?_)
    fun g r m κ p h => (hW.order_rootMultipole hχ hB mol h).2
  obtain ⟨m, κ, p, h2⟩ := h1 h
  exact (hW.order_rootMultipole hχ hB mol h2).1

theorem IsSimpleRoot.isRootOperator (hdet : IsUnit (R.matrixAt (0 : ℂ)).det) (J : ℕ) :
    IsRootOperator mol (fun j => 2 * (constantCoeff (χ (i₀, i₀))).coeff (-1) ^ 2 *
      constantCoeff (R.coordAt (matCoord (B 1) (W i₀) j) (0 : ℂ)))
        ((constantCoeff (χ (i₀, i₀))).coeff (-1)) ((R.rootLevel mol B W χ).toOperator J 1) := by
  refine RayOperator.isRootOperator (hW.isBounded hχ hB mol hdet)
    (R.isDerivRegular_rootOperator hdet).halfDiv (fun h m => ?_) J
  rw [← (hW.polyOrder hχ hB mol h).2]
  rfl

theorem IsSimpleRoot.potential_eq (t : ℂˣ) {g N : ℕ} (hg : 1 ≤ g) (hN : g ≤ N) :
    (R.rootOperator mol (fun i => matCoord (tMatrix B t) (W i)) χ).potential g =
      ∑ r ∈ Finset.Icc (-N : ℤ) N, MvPolynomial.C (C (algebraMap ℂ ℂ⸨X⸩ ((t : ℂ) ^ r))) *
        R.rootMultipole mol B W χ g r := by
  refine (R.map_tMultipole mol B W χ (g - 1) t).symm.trans ((map_tagValue
    (hW.polyOrder hχ hB mol (g - 1)).1 t (N := N) (by omega)).trans ?_)
  simp only [rootMultipole, show g ≠ 0 by omega, ite_false]

theorem IsSimpleRoot.isRootRegular (hdet : IsUnit (R.matrixAt (0 : ℂ)).det) (t : ℂˣ) :
    (R.rootOperator mol (fun i => matCoord (tMatrix B t) (W i)) χ).IsRootRegular := by
  refine ⟨R.isDerivRegular_rootOperator hdet, fun g m hg => ?_⟩
  rw [hW.potential_eq hχ hB mol t hg le_rfl, MvPolynomial.coeff_sum]
  refine StartsAt.sum fun r _ => ?_
  rw [MvPolynomial.coeff_C_mul]
  refine ((startsAt_C_algebraMap _).mul (j := 1 - 2 * g) fun κ p hp => ?_).mono (by omega)
  by_contra h
  exact absurd (hW.order_rootMultipole hχ hB mol h).2.1 (by omega)

/-- A solution near the root is a solution of the level series at the number `t`. -/
theorem IsSimpleRoot.exists_isValueSolution (hdet : IsUnit (R.matrixAt (0 : ℂ)).det) (t : ℂˣ)
    {b : ℝ} {P S : expDecaying →ₗ[ℂ] expDecaying} (hP : IsReducedPair mol b P S)
    {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩}
    (h : (R.rootOperator mol (fun i => matCoord (tMatrix B t) (W i)) χ).IsGradedSolution polyMap
      rootDeriv P S Φ) :
    ∃ F : ℕ → Coefficients d expDecaying,
      (∀ J, IsValueSolution P S mulPolynomial ((R.rootLevel mol B W χ).toOperator J) t J F) ∧
        (∀ j δ k a, (F j δ k a).1 0 = 0) ∧
          ∀ ψ : Module.Dual ℂ expDecaying,
            ψ (F 0 0 0 0) = ((constantCoeff (Φ 0 ψ)).coeff 0).coeff 0 := by
  have hO := hW.isRootRegular hχ hB mol hdet t
  have hc : (R.rootOperator mol (fun i => matCoord (tMatrix B t) (W i)) χ).potential 1 =
    MvPolynomial.C _ := tagPoly_zero _ _ _ _
  obtain ⟨F, hF, hlog⟩ := h.exists_coefficients hO hc hP
  refine ⟨F, fun J => LevelForm.isValueSolution (hW.isBounded hχ hB mol hdet) h.negative
    (fun n ψ => (h.isVectorFamily hO hc hP n).starts ψ) hF hlog fun n N hn hN ψ => ?_,
    fun j δ k a => ?_, fun ψ => ?_⟩
  · have h1 := h.equation' hn ψ
    have h2 := RayOperator.source_eq_act (Φ := Φ) hN (K := R.rootMultipole mol B W χ)
      (fun r => ite_eq_left rfl) (fun g hg => hW.potential_eq hχ hB mol t (Finset.mem_Icc.1 hg).1
        (Finset.mem_Icc.1 hg).2) n (ψ ∘ₗ (P + S))
    rw [rootForm_rotated (W := W)] at h2
    rw [h2] at h1
    exact h1
  · refine (hF j δ k a (evalFun 0)).trans ?_
    rw [regroup]
    split_ifs
    · rw [h.origin]
      rfl
    · rfl
  · rw [hF, regroup]
    exact ite_eq_left (by simp)

end Level

end Rays

end MolecularGround
