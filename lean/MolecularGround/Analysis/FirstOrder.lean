module

public import MolecularGround.Analysis.FarSolution

/-!
# The first series of a solution

The coefficients of `Φ 0` at `η = 0` solve an equation of the first order in one variable. Far away
its solutions are the multiples of one series, so `Φ 0` is this series times a vector.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

section

variable {ι K A : Type*} [Fintype ι] [CommRing K] [Algebra ℂ K] [CommRing A]
  {O : RayOperator ι K} {j : K →+* A} {D : A →+ A} {P S : expDecaying →ₗ[ℂ] expDecaying}
  {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι A} {c₁ : MvPowerSeries ι K}

namespace RayOperator

/-- The equation for `Φ 0`. -/
theorem IsGradedSolution.first (h : O.IsGradedSolution j D P S Φ)
    (hc : O.potential 1 = MvPolynomial.C c₁) (hPP : P ∘ₗ P = P) (hPS : P ∘ₗ S = 0)
    (ψ : Module.Dual ℂ expDecaying) :
    coeffMap D (Φ 0 ψ) + map j (O.halfDiv + c₁) * Φ 0 ψ = 0 := by
  classical
  have h1 : ∀ n ≤ (1 : ℤ), ∀ N ≥ 1, ∀ ψ, O.source j D Φ N n ψ =
      coeffMap D (Φ (n - 1) ψ) + map j (O.halfDiv + c₁) * Φ (n - 1) ψ := fun n hn N hN ψ => by
    have h2 : ∀ a, O.space j D a 0 = 0 := fun a => by simp [space]
    rw [source_split hc _ hN, h.negative (n - 2) (by omega)]
    simp only [h2, Finset.sum_const_zero, mul_zero, sub_zero, add_eq_left]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hp
    have h5 := (Finset.mem_Icc.1 h4).1
    rw [h.negative (n - p) (by omega), mul_zero]
  have h2 : ∀ ψ, Φ 0 ψ = Φ 0 (ψ ∘ₗ P) := fun ψ => by
    have h3 := h.equation 0 ψ
    rw [← source_eq h.negative (Nat.zero_le 1), h1 _ (by norm_num) 1 le_rfl,
      h.negative (((0 : ℕ) : ℤ) - 1) (by norm_num), map_zero, mul_zero, add_zero, add_zero] at h3
    exact sub_eq_zero.1 h3
  have h3 := h.equation 1 (ψ ∘ₗ P)
  rw [LinearMap.comp_assoc, hPP, sub_self, zero_add, LinearMap.comp_assoc, LinearMap.comp_add,
    hPP, hPS, add_zero, h1 _ (by norm_num) 1 le_rfl] at h3
  rw [h2]
  exact h3

end RayOperator

end

namespace Rays

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Rays ι} {P S : expDecaying →ₗ[ℂ] expDecaying}
  {H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)} {c₁ : MvPowerSeries ι ℂ⸨X⸩} {γ : ℂ}
  {A : expDecaying} {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩}

/-- Far away `Φ 0` at `η = 0` is a multiple of one series. -/
theorem exists_leading (h : (R.operator H).IsGradedSolution polyMap (farDeriv γ) P S Φ)
    (hc : (R.operator H).potential 1 = MvPolynomial.C c₁) (hPP : P ∘ₗ P = P) (hPS : P ∘ₗ S = 0)
    (h0 : ∀ n ψ, StartsAt 0 (Φ n ψ))
    (hψ : ∀ ψ, (constantCoeff (Φ 0 ψ)).coeff 0 = Polynomial.C (ψ A)) (hA : A ≠ 0) :
    ∃ μ ≠ 0, farDeriv γ μ + polyMap (constantCoeff ((R.operator H).halfDiv + c₁)) * μ = 0 ∧
      ∀ ψ, constantCoeff (Φ 0 ψ) = polyMap (algebraMap ℂ _ (ψ A)) * μ := by
  classical
  let O := R.operator H
  let D₁ := (shiftDeriv logDerivation (-1) 1).toAddMonoidHom
  let u := RayOperator.firstCoeff O polyMap γ c₁
  have hu : StartsAt 1 u := (R.isRegular_operator H γ).startsAt_firstCoeff hc
  have h1 : ∀ ψ, farDeriv γ (constantCoeff (Φ 0 ψ)) + polyMap (constantCoeff (O.halfDiv + c₁)) *
      constantCoeff (Φ 0 ψ) = 0 := fun ψ => by
    have h2 := congrArg constantCoeff (h.first hc hPP hPS ψ)
    rwa [map_add, map_mul, constantCoeff_map, map_zero] at h2
  have h2 : ∀ m, farDeriv γ m + polyMap (constantCoeff (O.halfDiv + c₁)) * m =
      shiftDeriv logDerivation (-1) 1 m + constantCoeff u * m := fun m => by
    change shiftDeriv logDerivation (-1) 1 m - polyMap (HahnSeries.single 1 γ) * m + _ = _
    rw [show constantCoeff u = polyMap (constantCoeff (O.halfDiv + c₁)) -
      polyMap (HahnSeries.single 1 γ) from
        (map_sub constantCoeff _ _).trans (by rw [constantCoeff_map, constantCoeff_C])]
    ring
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ : Module.Dual ℂ expDecaying, ψ A = 1 := by
    obtain ⟨ψ, h3⟩ : ∃ ψ : Module.Dual ℂ expDecaying, ψ A ≠ 0 := by
      by_contra! h3
      exact hA ((Module.forall_dual_apply_eq_zero_iff ℂ A).1 h3)
    exact ⟨(ψ A)⁻¹ • ψ, inv_mul_cancel₀ h3⟩
  have h3 : ∀ j ≤ (1 : ℤ), (constantCoeff u).coeff j = 0 := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact hu 0 j hj
    have h4 := coeff_deriv_add_mul (h0 0 ψ₀) hu 0
    have h5 : coeff 0 (coeffMap D₁ (Φ 0 ψ₀) + u * Φ 0 ψ₀) = 0 := by
      rw [map_add, coeff_coeffMap, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, map_mul]
      exact (h2 _).symm.trans (h1 ψ₀)
    rw [h5, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hψ, hψ₀] at h4
    simpa using h4.symm
  refine ⟨constantCoeff (Φ 0 ψ₀), fun h4 => ?_, h1 ψ₀, fun ψ => ?_⟩
  · have h5 := hψ ψ₀
    rw [h4, hψ₀] at h5
    simp at h5
  · have h4 : ψ = ψ A • ψ₀ + (ψ - ψ A • ψ₀) := by abel
    have h5 : constantCoeff (Φ 0 (ψ - ψ A • ψ₀)) = 0 := by
      refine eq_zero_of_constant (α := -1) (by norm_num) h3 ((h2 _).symm.trans (h1 _)) ?_
      rw [hψ]
      simp [hψ₀]
    conv_lhs => rw [h4]
    rw [h.add, map_add, h5, add_zero, h.smul, map_mul, constantCoeff_C]

end Rays

end MolecularGround
