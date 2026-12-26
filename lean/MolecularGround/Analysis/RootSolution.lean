module

public import MolecularGround.Analysis.RootTransfer

/-!
# The formal solution at one point gives a solution near the root

`exists_rootSolution` starts from a solution far away. This file reads the multipoles of a formal
solution at one point as the multipoles on the ray (`rayMultipoles_eq`) and connects the two
(`IsPointSolution.exists_rootSolution`).
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Rays ι} {k : ℕ} {mol : Molecule}
  {W : Fin k → Fin 3 → ι → ℂ}

namespace Rays

theorem substHom_V (a : ι) : substHom R.ξ (R.V a) = R.ξ a := by
  refine eq_of_pderiv_eq (fun l => ?_) ?_
  · rw [pderiv_substHom, Finset.sum_eq_single a, R.pderiv_V, ite_eq_left rfl, map_one, mul_one]
    · intro b _ hb
      rw [R.pderiv_V, ite_eq_right hb, map_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ a) h
  · rw [constantCoeff_substHom, ξ, map_add, map_mul, ε, constantCoeff_X, zero_mul, add_zero,
      constHom, constantCoeff_substHom, ϑ, map_mul, map_mul, constantCoeff_C,
      MvPowerSeries.constantCoeff_inv, R.r_zero, mul_right_comm, mul_inv_cancel₀ R.rate_ne, one_mul]

/-- Functions of the position as functions on the ray far away. -/
def farHom (R : Rays ι) : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries ι ℂ⸨X⸩ :=
  { splitHom.comp (substHom R.ξ) with
    commutes' := fun c => by
      change splitHom (substHom R.ξ (C c)) = _
      rw [substHom_C, splitHom_C, MvPowerSeries.algebraMap_apply, algebraMap_laurent] }

/-- An inverse length far away. -/
def farLength (R : Rays ι) (χ : MvPowerSeries ι ℂ) : MvPowerSeries ι ℂ⸨X⸩ :=
  C (HahnSeries.single 1 1) * R.farHom χ

/-- A linear function of the position. -/
def coord (R : Rays ι) (U : ι → ℂ) : MvPowerSeries ι ℂ := ∑ a, C (U a) * R.V a

theorem farHom_coord (U : ι → ℂ) :
    R.farHom (R.coord U) = C (HahnSeries.single 1 1) * R.coordAt U farParam := by
  rw [coord, map_sum, coordAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : R.farHom (R.V a) = C (HahnSeries.single 1 1) * R.pointAt farParam a := by
    rw [← splitHom_ξ, ← substHom_V]
    rfl
  have h2 : R.farHom (C (U a)) = lift (C (U a)) := by
    refine (R.farHom.commutes (U a)).trans ?_
    rw [lift, map_C, MvPowerSeries.algebraMap_apply]
  rw [map_mul, h1, h2]
  ring

theorem coord_eq_farHom (U : ι → ℂ) :
    R.coordAt U farParam = C farParam * R.farHom (R.coord U) := by
  rw [farHom_coord]
  linear_combination -(R.coordAt U farParam) * C_ε_mul_farParam (ι := ι)

theorem farLength_sq {U : Fin 3 → ι → ℂ} {χ : MvPowerSeries ι ℂ}
    (h : χ ^ 2 * ∑ j, R.coord (U j) ^ 2 = 1) : R.farLength χ ^ 2 * R.sqAt U farParam = 1 := by
  have h1 := congrArg R.farHom h
  rw [map_mul, map_pow, map_sum, map_one] at h1
  have h2 : R.sqAt U farParam = C farParam ^ 2 * ∑ j, R.farHom (R.coord (U j) ^ 2) := by
    rw [sqAt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [coord_eq_farHom, map_pow, mul_pow]
  rw [h2, farLength, ← h1]
  linear_combination (R.farHom χ ^ 2 * ∑ j, R.farHom (R.coord (U j) ^ 2)) *
    (C (HahnSeries.single 1 1) * C farParam + 1) * C_ε_mul_farParam (ι := ι)

/-- The multipoles of a formal solution at one point are the multipoles on the ray. -/
theorem multipoleAt_far (χ : Fin k × Fin k → MvPowerSeries ι ℂ) (h : ℕ) :
    R.multipoleAt mol W farParam (fun p => R.farLength (χ p)) h =
      MvPolynomial.C (C (HahnSeries.single 1 1) ^ (h + 1)) *
        (tagPoly mol (fun i => χ (i, i)) (fun i j => χ (i, j)) (fun i j => R.coord (W i j)) h).map
          ((splitHom (S := ℂ)).comp (substHom R.ξ)) := by
  refine Eq.trans ?_ ((tagPoly_scale mol (C_ε_mul_farParam (ι := ι)) _ _ _ h).trans
    (congrArg _ (map_tagPoly mol R.farHom _ _ _ h).symm))
  simp only [multipoleAt, coord_eq_farHom]
  rfl

end Rays

/-- **A formal solution at one point gives a solution near the root.** -/
theorem IsPointSolution.exists_rootSolution {P S : expDecaying →ₗ[ℂ] expDecaying} {γ : ℂ}
    {A : expDecaying} {g : ℕ → Module.Dual ℂ expDecaying →ₗ[ℂ] MvPowerSeries ι PhaseRing}
    {χ : Fin k × Fin k → MvPowerSeries ι ℂ}
    (h : IsPointSolution P S (tagPoly mol (fun i => χ (i, i)) (fun i j => χ (i, j))
      fun i j => R.coord (W i j)) (C R.rate * R.r⁻¹) R.V R.κ γ A g)
    (hχ : ∀ p, χ p ^ 2 * ∑ j, R.coord (Rays.pairCoord W p j) ^ 2 = 1) (hPP : P ∘ₗ P = P)
    (hPS : P ∘ₗ S = 0) (hA : A ≠ 0) (hdet : IsUnit (R.matrixAt (0 : ℂ)).det)
    (hroot : ∀ p, ¬ Polynomial.X ^ 2 ∣ R.sqPoly (Rays.pairCoord W p)) :
    ∃ χ' : Fin k × Fin k → MvPowerSeries ι ℂ⸨X⸩,
      (∀ p, χ' p ^ 2 * R.sqAt (Rays.pairCoord W p) rootParam = 1) ∧
      ∃ Φ' : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩,
        (R.rootOperator mol W χ').IsGradedSolution polyMap Rays.rootDeriv P S Φ' ∧
        ∀ ψ, ((constantCoeff (Φ' 0 ψ)).coeff 0).coeff 0 = ψ A := by
  obtain ⟨Φ, h1, h2, h3⟩ := Rays.exists_isGradedSolution h (tagPoly_zero _ _ _ _) hPP hPS hA
  have h4 := R.isImage_operator (H := tagPoly mol (fun i => χ (i, i)) (fun i j => χ (i, j))
    fun i j => R.coord (W i j))
  rw [← funext fun h => Rays.multipoleAt_far (mol := mol) (W := W) χ h] at h4
  obtain ⟨c₁, h5⟩ : ∃ c₁, (R.operator (tagPoly mol (fun i => χ (i, i)) (fun i j => χ (i, j))
      fun i j => R.coord (W i j))).potential 1 = MvPolynomial.C c₁ :=
    ⟨_, (h4.potential 1 le_rfl).symm.trans ((congrArg _ (tagPoly_zero _ _ _ _)).trans
      (MvPolynomial.map_C _ _))⟩
  obtain ⟨μ, h6, h7, h8⟩ := Rays.exists_leading h1 h5 hPP hPS h2 h3 hA
  have h10 : constantCoeff ((R.operator (tagPoly mol (fun i => χ (i, i)) (fun i j => χ (i, j))
      fun i j => R.coord (W i j))).halfDiv + c₁) = _ :=
    (Rays.map_firstTerm h4).trans (by rw [Rays.firstTerm, h5, MvPolynomial.coeff_zero_C]) |>.symm
  rw [h10] at h7
  have h9 := h4.isGradedSolution_iff.2 h1
  exact Rays.exists_rootSolution (fun p => Rays.farLength_sq (hχ p)) h9 h6 h7 h8 hPP hPS hdet hroot

end MolecularGround
