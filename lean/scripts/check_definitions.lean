module

public import MolecularGround.MainTheorems

/-!
Checks on examples that the fractions in the definitions are fractions of real or complex numbers.
Run it in this folder with `lake env lean scripts/check_definitions.lean`.
-/

open MolecularGround

noncomputable section

/-- Two electrons that leave have the exponent `5/2` without the Coulomb terms. -/
example (mol : Molecule) (q : ℕ) (D : ℝ) : tagExponent mol q D (0 : Config 2) = 5 / 2 := by
  norm_num [tagExponent]

/-- One term `s^{k/2} (log s)ᵃ` as a series. -/
def term (k : ℤ) (a : ℕ) : LevelSeries 0 := fun _ _ k' a' _ => if k' = k ∧ a' = a then 1 else 0

/-- The derivative of `s^{1/2}` is `½ s^{-1/2}`. -/
example : shiftedDeriv 0 (term 1 0) 0 0 (-1) 0 0 = 1 / 2 := by
  norm_num [shiftedDeriv, term]

/-- The derivative of `s^{-1/2}` is `-½ s^{-3/2}`. -/
example : shiftedDeriv 0 (term (-1) 0) 0 0 (-3) 0 0 = -(1 / 2) := by
  norm_num [shiftedDeriv, term]

/-- The derivative of `s^{1/2} log s` is `½ s^{-1/2} log s + s^{-1/2}`. -/
example : shiftedDeriv 0 (term 1 1) 0 0 (-1) 1 0 = 1 / 2 ∧
    shiftedDeriv 0 (term 1 1) 0 0 (-1) 0 0 = 1 := by
  norm_num [shiftedDeriv, term]

/-- The operator at a root has the coefficients `1/2` and `3/8` of `z` and `z²` in `(1 - z)^{-1/2}`.
-/
example (mol : Molecule) (ζ : Fin 3 → ℂ) (c : ℂ) (L : LevelOperator 0)
    (h : IsRootOperator mol ζ c L) :
    L ⟨1, 0, -3, 0, 0⟩ = MvPolynomial.C (c * (1 / 2)) *
      ((∑ i, MvPolynomial.C (ζ i) * MvPolynomial.X i) ^ 1 -
        MvPolynomial.C (∑ a, mol.charge a * (∑ i, ζ i * mol.position a i) ^ 1)) ∧
    L ⟨2, 0, -5, 0, 0⟩ = MvPolynomial.C (c * (3 / 8)) *
      ((∑ i, MvPolynomial.C (ζ i) * MvPolynomial.X i) ^ 2 -
        MvPolynomial.C (∑ a, mol.charge a * (∑ i, ζ i * mol.position a i) ^ 2)) := by
  have h1 : ((Nat.centralBinom 1 : ℕ) : ℂ) / 4 ^ 1 = 1 / 2 := by
    norm_num [Nat.centralBinom, Nat.choose]
  have h2 : ((Nat.centralBinom 2 : ℕ) : ℂ) / 4 ^ 2 = 3 / 8 := by
    norm_num [Nat.centralBinom, Nat.choose]
  constructor
  · rw [h _ rfl, ite_eq_left (by simp), ← h1]; rfl
  · rw [h _ rfl, ite_eq_left (by simp), ← h2]; rfl
