module

public import MolecularGround.Analysis.NegativeOrders

/-!
# The formal solution far away

The sum of the terms of a formal solution, multiplied by the exponential function of the difference
of the phases, is a solution of the equations in each order (`Rays.exists_isGradedSolution`).
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι]

/-! ### Powers of `ε` -/

theorem startsAt_splitHom_of_dvd {S : Type*} [CommRing S] [Algebra ℂ S]
    {f : MvPowerSeries (Option ι) S} {m : ℕ} (h : X none ^ m ∣ f) : StartsAt m (splitHom f) := by
  obtain ⟨g, rfl⟩ := h
  have h1 : ∀ m : ℕ, StartsAt m (splitHom (X none ^ m : MvPowerSeries (Option ι) S)) := fun m => by
    induction m with
    | zero => exact startsAt_splitHom _
    | succ m ih =>
      rw [pow_succ, map_mul, Nat.cast_succ]
      refine ih.mul ?_
      classical
      rw [splitHom_X]
      intro κ k hk
      rw [coeff_C]
      split_ifs
      exacts [HahnSeries.coeff_single_of_ne hk.ne, HahnSeries.coeff_zero]
  rw [map_mul, ← add_zero (m : ℤ)]
  exact (h1 m).mul (startsAt_splitHom g)

omit [Fintype ι] in
theorem map_ε_pow {S : Type*} [CommRing S] (φ : ℂ →+* S) (m : ℕ) :
    map φ (Rays.ε ^ m : MvPowerSeries (Option ι) ℂ) = X none ^ m := by
  rw [map_pow, Rays.ε, map_X]

theorem startsAt_part {F : MvPowerSeries (Option ι) PhaseRing} {m : ℕ}
    (h : inclusion Rays.ε ^ m ∣ F) (n : ℤ) : StartsAt m (part n F) := by
  obtain ⟨g, rfl⟩ := h
  rw [← map_pow, part_inclusion_mul, polyMap, map_laurentMap_splitHom, map_ε_pow, part_apply,
    ← map_mul]
  exact startsAt_splitHom_of_dvd (dvd_mul_right _ _)

theorem startsAt_polyMap {f : MvPowerSeries (Option ι) ℂ} {m : ℕ} (h : Rays.ε ^ m ∣ f) :
    StartsAt m (map polyMap (splitHom f)) := by
  rw [polyMap, map_laurentMap_splitHom]
  refine startsAt_splitHom_of_dvd ?_
  rw [← map_ε_pow Polynomial.C]
  exact map_dvd _ h

namespace Rays

variable [DecidableEq ι] (R : Rays ι)

theorem isRegular_operator (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)) (γ : ℂ) :
    (R.operator H).IsRegular polyMap (farDeriv γ) where
  gradient a l := startsAt_polyMap (m := 1) (by
    rw [pow_one, mul_assoc]
    exact dvd_mul_right _ _)
  normal a := startsAt_polyMap (m := 0) (by
    rw [pow_zero]
    exact one_dvd _)
  halfDiv := startsAt_polyMap (m := 1) (by
    rw [pow_one]
    exact (Finset.dvd_sum fun a _ => Finset.dvd_sum fun l _ =>
      (mul_assoc ε _ _).symm ▸ dvd_mul_right _ _).mul_left _)
  potential p m := by
    rw [operator, MvPolynomial.coeff_map, MvPolynomial.coeff_map, rayMultipole,
      MvPolynomial.coeff_C_mul]
    exact startsAt_polyMap (dvd_mul_right _ _)
  deriv m f hf k hk := by
    have h1 : (farDeriv γ f).coeff k = (shiftDeriv logDerivation (-1) 1 f).coeff k -
      (polyMap (HahnSeries.single 1 γ) * f).coeff k := rfl
    have h2 := coeff_shiftDeriv logDerivation (-1) 1 f (k - 1)
    rw [sub_add_cancel] at h2
    rw [h1, h2, hf _ (by omega), smul_zero, map_zero, zero_add, zero_sub, neg_eq_zero]
    refine coeff_mul_of_lt (i := 1) (fun k hk => ?_) hf (by omega)
    rw [polyMap, coeff_laurentMap, HahnSeries.coeff_single_of_ne hk.ne, map_zero]

/-! ### The whole sum -/

variable (g : ℕ → Module.Dual ℂ expDecaying →ₗ[ℂ] MvPowerSeries ι PhaseRing)

/-- The sum of all terms. -/
def fullSum (ψ : Module.Dual ℂ expDecaying) : MvPowerSeries (Option ι) PhaseRing := fun κ =>
  ∑ i ∈ Finset.range (κ none + 1), coeff κ (R.term g i ψ)

theorem coeff_fullSum (ψ : Module.Dual ℂ expDecaying) (κ : Option ι →₀ ℕ) :
    coeff κ (R.fullSum g ψ) = ∑ i ∈ Finset.range (κ none + 1), coeff κ (R.term g i ψ) := rfl

theorem dvd_fullSum_sub (M : ℕ) (ψ : Module.Dual ℂ expDecaying) :
    inclusion ε ^ (M + 1) ∣ R.fullSum g ψ - R.partialSum g M ψ := by
  rw [← map_pow]
  refine (dvd_of_eq (map_ε_pow _ _)).trans (X_pow_dvd_iff.2 fun κ hκ => ?_)
  have h1 : ∀ i ∉ Finset.range (κ none + 1), coeff κ (R.term g i ψ) = 0 := fun i hi => by
    refine X_pow_dvd_iff.1 (?_ : X none ^ i ∣ _) κ (by simpa using hi)
    refine (dvd_of_eq ((map_ε_pow (algebraMap ℂ PhaseRing) _).symm.trans
      (map_pow inclusion ε i))).trans ?_
    rw [term]
    exact (dvd_mul_right (inclusion ε ^ i) _).mul_left _
  rw [map_sub, partialSum, map_sum, sub_eq_zero]
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => h1 i hi

theorem fullSum_add (ψ ψ' : Module.Dual ℂ expDecaying) :
    R.fullSum g (ψ + ψ') = R.fullSum g ψ + R.fullSum g ψ' := by
  ext κ : 1
  rw [map_add, coeff_fullSum, coeff_fullSum, coeff_fullSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add, term, term, term, ← mul_add, ← mul_add, ← map_add, ← map_add]

theorem fullSum_smul (c : ℂ) (ψ : Module.Dual ℂ expDecaying) :
    R.fullSum g (c • ψ) = inclusion (C c) * R.fullSum g ψ := by
  rw [inclusion_C_mul]
  ext κ : 1
  change _ = c • coeff κ (R.fullSum g ψ)
  rw [coeff_fullSum, coeff_fullSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : R.term g i (c • ψ) = c • R.term g i ψ := by
    rw [← inclusion_C_mul, term, map_smul, ← inclusion_C_mul, map_mul, pull_C, term]
    ring
  rw [h]
  rfl

/-- The coefficients of `λ⁻ⁿ` of the sum without the factor `e^{λκ}`. -/
def farSeries (E : MvPowerSeries (Option ι) PhaseRing) (n : ℤ) (ψ : Module.Dual ℂ expDecaying) :
    MvPowerSeries ι (Polynomial ℂ)⸨X⸩ := part n (E * R.fullSum g ψ)

variable {R g} {P S : expDecaying →ₗ[ℂ] expDecaying}
  {H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)}
  {γ : ℂ} {A : expDecaying} {E : MvPowerSeries (Option ι) PhaseRing}

/-- The first term gives the coefficients at `ε = 0`. -/
theorem farSeries_first (h : IsPointSolution P S H (C R.rate * R.r⁻¹) R.V R.κ γ A g)
    (hE : atZero E = 1) (ψ : Module.Dual ℂ expDecaying) :
    (∀ n < 0, StartsAt 1 (R.farSeries g E n ψ)) ∧
      (constantCoeff (R.farSeries g E 0 ψ)).coeff 0 = Polynomial.C (ψ A) := by
  obtain ⟨z, hz⟩ := h.phaseFree ψ
  let z₂ : MvPowerSeries (Option ι) (Polynomial ℂ) :=
    substHom (fun a => map Polynomial.C (R.ξ a)) z
  have h1 : R.pull (g 0 ψ) = map LaurentPolynomial.C z₂ := by
    rw [hz, map_substHom]
    exact congrArg (fun ξ => substHom ξ (map LaurentPolynomial.C z)) (funext fun a =>
      MvPowerSeries.ext fun κ => rfl)
  have h2 : inclusion ε ^ 1 ∣ E * R.fullSum g ψ - map LaurentPolynomial.C z₂ := by
    have h3 := R.dvd_fullSum_sub g 0 ψ
    have h4 : inclusion ε ^ 1 ∣ E - 1 := by
      refine (dvd_of_eq ((pow_one _).trans (map_X _ _))).trans (X_dvd_iff_atZero.2 ?_)
      rw [map_sub, hE, map_one, sub_self]
    have h5 : R.partialSum g 0 ψ = R.pull (g 0 ψ) := by
      rw [partialSum, Finset.sum_range_one, term, pow_zero, one_mul, Nat.cast_zero, neg_zero, lamC,
        PhaseRing.lam_zero, map_one, one_mul]
    rw [h5, zero_add] at h3
    rw [← h1]
    convert (h3.mul_left E).add (h4.mul_right (R.pull (g 0 ψ))) using 1
    ring
  have h3 : ∀ n, StartsAt 1 (R.farSeries g E n ψ - part n (map LaurentPolynomial.C z₂)) :=
    fun n => by
      rw [farSeries, ← map_sub]
      exact startsAt_part h2 n
  have h4 : ∀ n, part n (map LaurentPolynomial.C z₂) = if n = 0 then splitHom z₂ else 0 := by
    intro n
    have h5 : mapCoeff ((PhaseRing.grade n).restrictScalars ℂ) (map LaurentPolynomial.C z₂) =
        if n = 0 then z₂ else 0 := by
      ext κ : 1
      refine (LaurentPolynomial.C_apply (coeff κ z₂) (-n)).trans ?_
      rw [apply_ite (coeff κ), map_zero]
      exact if_congr neg_eq_zero rfl rfl
    rw [part_apply, h5]
    split_ifs
    exacts [rfl, map_zero _]
  have h5 : constantCoeff z = Polynomial.C (ψ A) := by
    have h6 := h.leading ψ
    rw [hz, constantCoeff_map] at h6
    have h7 := congrArg (fun f : PhaseRing => f.coeff 0) h6
    exact (LaurentPolynomial.C_apply _ 0).symm.trans (h7.trans (LaurentPolynomial.C_apply _ 0))
  refine ⟨fun n hn => ?_, ?_⟩
  · have h6 := h3 n
    rwa [h4, ite_eq_right hn.ne, sub_zero] at h6
  · have h6 := h3 0 0 0 one_pos
    rw [h4, ite_eq_left rfl, map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h6
    refine h6.trans ?_
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_splitHom, coeff_atOrigin_zero,
      constantCoeff_substHom, h5]

/-- The equations up to high powers of `ε`. -/
theorem farSeries_equation (h : IsPointSolution P S H (C R.rate * R.r⁻¹) R.V R.κ γ A g)
    (hE : R.rayEuler E = 0) (hE' : ∀ a, R.grad a E = lamC 1 *
      (inclusion (constHom (R.ϑ a)) - inclusion (C R.rate) * R.pull (inclusion (R.unit a)) +
        inclusion ε * R.pull (inclusion (pderiv a R.κ))) * E) (M : ℕ) (n : ℤ)
    (ψ : Module.Dual ℂ expDecaying) :
    StartsAt (M + 1) (R.farSeries g E n ψ - R.farSeries g E n (ψ ∘ₗ P) +
      (R.operator H).source polyMap (farDeriv γ) (R.farSeries g E) (M + 2) n (ψ ∘ₗ (P + S))) := by
  let Ψ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩ :=
    fun n ψ => part n (E * R.partialSum g M ψ)
  have h1 : ∀ n ψ, StartsAt ((M + 1 : ℕ) : ℤ) (R.farSeries g E n ψ - Ψ n ψ) := fun n ψ => by
    change StartsAt _ (part n _ - part n _)
    rw [← map_sub, ← mul_sub]
    exact startsAt_part ((R.dvd_fullSum_sub g M ψ).mul_left E) n
  have h2 := startsAt_part (exp_mul_partialSum_equation h hE hE' (M := M) (N := M + 2)
    (by omega) (by omega) ψ) n
  have h3 : part n (E * R.partialSum g M ψ - E * R.partialSum g M (ψ ∘ₗ P) +
      (R.rayKinetic γ (E * R.partialSum g M (ψ ∘ₗ (P + S))) + ∑ p ∈ Finset.Icc 1 (M + 2),
        lamC (-p) * polyAct mulMap ((R.rayMultipole H p).map (inclusion : _ →ₐ[ℂ] _).toRingHom)
          (fun ψ => E * R.partialSum g M ψ) (ψ ∘ₗ (P + S)))) = Ψ n ψ - Ψ n (ψ ∘ₗ P) +
      (R.operator H).source polyMap (farDeriv γ) Ψ (M + 2) n (ψ ∘ₗ (P + S)) := by
    simp only [map_add, map_sub, map_sum, part_rayKinetic R H, part_multipole R H]
    rfl
  rw [h3] at h2
  have h5 := ((R.isRegular_operator H γ).startsAt_source (n := n) (fun n' _ => h1 n') (M + 2)
    (ψ ∘ₗ (P + S))).mono (i := ((M + 1 : ℕ) : ℤ)) (by omega)
  have h4 := (((h1 n ψ).sub (h1 n (ψ ∘ₗ P))).add h5).add h2
  have h6 : ∀ a b c a' b' c' : MvPowerSeries ι (Polynomial ℂ)⸨X⸩,
      a - a' - (b - b') + (c - c') + (a' - b' + c') = a - b + c := by
    intros
    ring
  rwa [RayOperator.source_sub, h6, Nat.cast_succ] at h4

/-- **The formal solution far away.** -/
theorem exists_isGradedSolution (h : IsPointSolution P S H (C R.rate * R.r⁻¹) R.V R.κ γ A g)
    {c₀ : MvPowerSeries ι ℂ} (hH : H 0 = MvPolynomial.C c₀) (hPP : P ∘ₗ P = P) (hPS : P ∘ₗ S = 0)
    (hA : A ≠ 0) : ∃ Φ, (R.operator H).IsGradedSolution polyMap (farDeriv γ) P S Φ ∧
      (∀ n ψ, StartsAt 0 (Φ n ψ)) ∧
      ∀ ψ, (constantCoeff (Φ 0 ψ)).coeff 0 = Polynomial.C (ψ A) := by
  obtain ⟨E, hE1, hE2, hE3⟩ := R.exists_exp_phase
  have h0 : ∀ n ψ, StartsAt 0 (R.farSeries g E n ψ) := fun n ψ => startsAt_splitHom _
  have h1 : (R.operator H).potential 1 =
      MvPolynomial.C (splitHom (ε ^ 1 * substHom R.ξ c₀)) := by
    change (R.rayMultipole H 1).map splitHom = _
    rw [rayMultipole, Nat.sub_self, hH, MvPolynomial.map_C, ← map_mul, MvPolynomial.map_C]
  have h2 : ∃ ψ : Module.Dual ℂ expDecaying, ψ A ≠ 0 := by
    by_contra! h2
    exact hA ((Module.forall_dual_apply_eq_zero_iff ℂ A).1 h2)
  have h3 := (R.isRegular_operator H γ).eq_zero_of_neg h1 hPP hPS (farSeries_equation h hE2 hE3) h0
    (fun n hn ψ => (farSeries_first h hE1 ψ).1 n hn)
    (h2.imp fun ψ hψ => ⟨_, hψ, (farSeries_first h hE1 ψ).2⟩)
  refine ⟨R.farSeries g E, ⟨fun n ψ ψ' => ?_, fun n c ψ => ?_, h3, fun n ψ => ?_, fun n => ?_⟩,
    h0, fun ψ => (farSeries_first h hE1 ψ).2⟩
  · rw [farSeries, fullSum_add, mul_add, map_add]
    rfl
  · rw [farSeries, fullSum_smul, mul_left_comm, part_inclusion_mul, splitHom_C, map_C,
      algebraMap_laurent]
    rfl
  · refine StartsAt.eq_zero fun m => ?_
    have h4 := farSeries_equation h hE2 hE3 (max m.toNat n) n ψ
    rw [RayOperator.source_eq h3 (by omega)] at h4
    exact h4.mono (by omega)
  · have h4 : R.fullSum g (evalFun 0) = 0 := by
      ext κ : 1
      rw [coeff_fullSum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [term, h.origin, map_zero, mul_zero, mul_zero, map_zero]
    rw [farSeries, h4, mul_zero, map_zero]

end Rays

end MolecularGround
