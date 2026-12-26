module

public import MolecularGround.Analysis.GradedEquation

/-!
# The orders of a formal solution begin at zero

After the change of the phase the series contain positive powers of `λ` term by term. The equations
show that their coefficients are zero.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι K S : Type*} [Fintype ι] [CommRing K] [Algebra ℂ K]

/-! ### The first coefficient -/

omit [Fintype ι] in
theorem coeff_deriv_add_mul [DecidableEq ι] {F u : MvPowerSeries ι (Polynomial ℂ)⸨X⸩} {m : ℤ}
    (hF : StartsAt m F) (hu : StartsAt 1 u) (κ : ι →₀ ℕ) :
    (coeff κ (coeffMap (shiftDeriv logDerivation (-1) 1).toAddMonoidHom F + u * F)).coeff (m + 1) =
      (-m : ℂ) • (coeff κ F).coeff m + Polynomial.derivative ((coeff κ F).coeff m) +
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal κ,
          (coeff x.1 u).coeff 1 * (coeff x.2 F).coeff m := by
  rw [map_add, HahnSeries.coeff_add, ← hu.coeff_mul_first hF, add_comm 1 m]
  congr 1
  refine (coeff_shiftDeriv logDerivation (-1) 1 _ m).trans ?_
  rw [neg_one_mul]
  rfl

omit [Fintype ι] in
/-- A solution of a homogeneous equation of the first order does not begin at `m ≠ 0`. -/
theorem StartsAt.succ {F u : MvPowerSeries ι (Polynomial ℂ)⸨X⸩} {m : ℤ} (hF : StartsAt m F)
    (hm : m ≠ 0) (hu : StartsAt 1 u) (hu0 : (constantCoeff u).coeff 1 = 0)
    (h : StartsAt (m + 2)
      (coeffMap (shiftDeriv logDerivation (-1) 1).toAddMonoidHom F + u * F)) :
    StartsAt (m + 1) F := by
  classical
  have h1 : ∀ κ, (coeff κ F).coeff m = 0 := fun κ => by
    induction hκ : κ.degree using Nat.strong_induction_on generalizing κ with
    | ind n ih =>
      have h2 := (coeff_deriv_add_mul hF hu κ).symm.trans (h κ (m + 1) (by omega))
      rw [Finset.sum_eq_zero, add_zero] at h2
      · exact eq_zero_of_smul_add_derivative (neg_ne_zero.2 (Int.cast_ne_zero.2 hm)) h2
      · intro x hx
        rcases eq_or_ne x.1 0 with h3 | h3
        · rw [h3, coeff_zero_eq_constantCoeff_apply, hu0, zero_mul]
        · have h4 := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)
          rw [map_add] at h4
          have h5 : x.1.degree ≠ 0 := fun h => h3 ((Finsupp.degree_eq_zero_iff _).1 h)
          rw [ih x.2.degree (by omega) x.2 rfl, mul_zero]
  intro κ k hk
  rcases (Int.lt_add_one_iff.1 hk).lt_or_eq with h2 | rfl
  exacts [hF κ k h2, h1 κ]

/-! ### The equations -/

namespace RayOperator

variable {O : RayOperator ι K} {j : K →+* (Polynomial ℂ)⸨X⸩} {γ : ℂ} {c₁ : MvPowerSeries ι K}
  {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩}
  {P S : expDecaying →ₗ[ℂ] expDecaying}

/-- The coefficient of the terms with one factor `ε`. -/
def firstCoeff (O : RayOperator ι K) (j : K →+* (Polynomial ℂ)⸨X⸩) (γ : ℂ)
    (c₁ : MvPowerSeries ι K) : MvPowerSeries ι (Polynomial ℂ)⸨X⸩ :=
  map j (O.halfDiv + c₁) - C (polyMap (HahnSeries.single 1 γ))

omit [Fintype ι] [Algebra ℂ K] in
theorem IsRegular.startsAt_firstCoeff (h : O.IsRegular j (farDeriv γ))
    (hc : O.potential 1 = MvPolynomial.C c₁) : StartsAt 1 (firstCoeff O j γ c₁) := by
  classical
  rw [firstCoeff, map_add]
  refine (h.halfDiv.add ?_).sub fun κ k hk => ?_
  · have h1 := h.potential 1 0
    rwa [hc, MvPolynomial.map_C, MvPolynomial.coeff_zero_C] at h1
  · rw [coeff_C]
    split_ifs
    · rw [polyMap, coeff_laurentMap, HahnSeries.coeff_single_of_ne hk.ne, map_zero]
    · exact HahnSeries.coeff_zero

/-- The operators up to terms with two factors `ε`. -/
theorem IsRegular.source_first (h : O.IsRegular j (farDeriv γ))
    (hc : O.potential 1 = MvPolynomial.C c₁) {m n : ℤ}
    (hΦ : ∀ n' < n, ∀ ψ, StartsAt m (Φ n' ψ)) {N : ℕ} (hN : 1 ≤ N) (ψ : Module.Dual ℂ expDecaying) :
    StartsAt (m + 2) (O.source j (farDeriv γ) Φ N n ψ -
      (coeffMap (shiftDeriv logDerivation (-1) 1).toAddMonoidHom (Φ (n - 1) ψ) +
        firstCoeff O j γ c₁ * Φ (n - 1) ψ)) := by
  have h1 : O.source j (farDeriv γ) Φ N n ψ -
      (coeffMap (shiftDeriv logDerivation (-1) 1).toAddMonoidHom (Φ (n - 1) ψ) +
        firstCoeff O j γ c₁ * Φ (n - 1) ψ) =
      ∑ p ∈ (Finset.Icc 1 N).erase 1, polyAct mulMap ((O.potential p).map (map j)) (Φ (n - p)) ψ -
        C (j (algebraMap ℂ K (1 / 2))) *
          ∑ a, O.space j (farDeriv γ) a (O.space j (farDeriv γ) a (Φ (n - 2) ψ)) := by
    rw [source_split hc Φ hN, firstCoeff, coeffMap_farDeriv]
    have h2 : coeffMap (shiftDeriv logDerivation (-1) 1).toAddMonoidHom
        (Φ (n - 1) ψ) = C (HahnSeries.single 1 1) * coeffMap
          (eulerMap logDerivation (-1)).toAddMonoidHom (Φ (n - 1) ψ) := by
      ext κ : 1
      rw [coeff_C_mul]
      rfl
    rw [h2]
    ring
  rw [h1]
  refine (StartsAt.sum fun p hp => ?_).sub ?_
  · have h2 := Finset.mem_erase.1 hp
    have h3 := (Finset.mem_Icc.1 h2.2).1
    have h4 := h2.1
    exact (h.startsAt_polyAct (hΦ (n - p) (by omega)) p ψ).mono (by omega)
  · rw [← zero_add (m + 2)]
    exact (startsAt_half j).mul (StartsAt.sum fun a _ =>
      (h.startsAt_space (h.startsAt_space (hΦ (n - 2) (by omega) ψ) a) a).mono (by omega))

theorem IsRegular.eq_zero_of_neg (h : O.IsRegular j (farDeriv γ))
    (hc : O.potential 1 = MvPolynomial.C c₁) (hPP : P ∘ₗ P = P) (hPS : P ∘ₗ S = 0)
    (heq : ∀ (M : ℕ) n ψ, StartsAt (M + 1) (Φ n ψ - Φ n (ψ ∘ₗ P) +
      O.source j (farDeriv γ) Φ (M + 2) n (ψ ∘ₗ (P + S))))
    (h0 : ∀ n ψ, StartsAt 0 (Φ n ψ)) (h1 : ∀ n < 0, ∀ ψ, StartsAt 1 (Φ n ψ))
    (hA : ∃ ψ, ∃ a ≠ 0, (constantCoeff (Φ 0 ψ)).coeff 0 = Polynomial.C a) :
    ∀ n < 0, ∀ ψ, Φ n ψ = 0 := by
  classical
  have hu := h.startsAt_firstCoeff hc
  -- the equation for functionals `ψ ∘ P`
  have h2 : ∀ (M : ℕ) n ψ, StartsAt (M + 1)
      (O.source j (farDeriv γ) Φ (M + 2) n (ψ ∘ₗ P)) := fun M n ψ => by
    have h3 := heq M n (ψ ∘ₗ P)
    rwa [LinearMap.comp_assoc, hPP, sub_self, zero_add, LinearMap.comp_assoc, LinearMap.comp_add,
      hPP, hPS, add_zero] at h3
  have hu0 : (constantCoeff (firstCoeff O j γ c₁)).coeff 1 = 0 := by
    obtain ⟨ψ, a, ha, hψ⟩ := hA
    have h3 : (constantCoeff (Φ 0 (ψ ∘ₗ P))).coeff 0 = Polynomial.C a := by
      have h4 := ((heq 0 0 ψ).sub (h.startsAt_source (n := 0) (fun n' _ => h0 n') (0 + 2)
        (ψ ∘ₗ (P + S)))) 0 0 one_pos
      rw [add_sub_cancel_right, map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h4
      exact h4.symm.trans hψ
    have h5 := h.source_first hc (n := 1) (fun n' _ => h0 n') (N := 1 + 2) (by omega) (ψ ∘ₗ P)
    have h6 := (h2 1 1 ψ).sub h5
    rw [sub_sub_cancel] at h6
    have h7 := (coeff_deriv_add_mul (h0 (1 - 1) (ψ ∘ₗ P)) hu 0).symm.trans (h6 0 (0 + 1) (by omega))
    rw [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, sub_self,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h3] at h7
    simpa [ha] using h7
  have h3 : ∀ m : ℕ, ∀ n < 0, ∀ ψ, StartsAt (m + 1) (Φ n ψ) := fun m => by
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      intro n hn ψ
      have h4 : StartsAt (m + 1 + 1) (Φ n (ψ ∘ₗ P)) := by
        refine (ih n hn _).succ (by omega) hu hu0 ?_
        have h5 := h.source_first hc (n := n + 1) (fun n' hn' => ih n' (by omega))
          (N := m + 2 + 2) (by omega) (ψ ∘ₗ P)
        rw [add_sub_cancel_right] at h5
        have h6 := (h2 (m + 2) (n + 1) ψ).sub (h5.mono (i := ((m + 2 : ℕ) : ℤ) + 1) (by
          push_cast; omega))
        rw [sub_sub_cancel] at h6
        exact h6.mono (by push_cast; omega)
      have h5 := (heq (m + 1) n ψ).sub ((h.startsAt_source (n := n) (fun n' hn' => ih n' (by omega))
        (m + 1 + 2) (ψ ∘ₗ (P + S))).mono (i := ((m + 1 : ℕ) : ℤ) + 1) (by push_cast; omega))
      rw [add_sub_cancel_right] at h5
      have h6 := h5.add (h4.mono (i := ((m + 1 : ℕ) : ℤ) + 1) (by push_cast; omega))
      rwa [sub_add_cancel] at h6
  exact fun n hn ψ => StartsAt.eq_zero fun m => (h3 m.toNat n hn ψ).mono (by omega)

end RayOperator

end MolecularGround
