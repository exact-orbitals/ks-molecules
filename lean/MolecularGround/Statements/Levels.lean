module

public import MolecularGround.Statements.OneElectron

/-!
# From one level to another

Near a complex zero of `x · x`, where `x` is the position of an electron that left, a formal
solution becomes a series in a variable `s` that solves an equation with the operator `h - b` of the
last electron (`RootSystems`). Rotations of the picture bring in a formal variable `t`. Such a
series at one level gives a series of the same kind at every other level (`OneJump`).

A series is a formal sum of the terms `tʳ η^δ s^{k/2} (log s)ᵃ u(y)`. The variables `η` describe the
direction in which the electron leaves. Only derivatives of bounded order in `η` at `η = 0` are
used.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- The formal series `∑ tʳ η^δ s^{k/2} (log s)ᵃ u(y)`, where `u = F r δ k a`. -/
abbrev LevelSeries (d : ℕ) := ℤ → (Fin d →₀ ℕ) → ℤ → ℕ → R3 → ℂ

/-- The operator `∂/∂s - β` on series. -/
def shiftedDeriv {d : ℕ} (β : ℝ) (F : LevelSeries d) : LevelSeries d := fun r δ k a y =>
  ((k : ℂ) / 2 + 1) * F r δ (k + 2) a y + ((a : ℂ) + 1) * F r δ (k + 2) (a + 1) y -
    β * F r δ k a y

/-- The exponents of the operator `tʳ η^κ s^{p/2} (∂/∂s)^j (∂/∂η)^ν`. -/
structure OperatorExponents (d : ℕ) where
  tPower : ℤ
  jetPower : Fin d →₀ ℕ
  sPower : ℤ
  sOrder : ℕ
  jetOrder : Fin d →₀ ℕ

/-- The operators `∑ P(y) tʳ η^κ s^{p/2} (∂/∂s)^j (∂/∂η)^ν`, where the polynomials `P` in `y` are
the values. -/
abbrev LevelOperator (d : ℕ) := OperatorExponents d → MvPolynomial (Fin 3) ℂ

/-- The operator `L` applied to the series `F`, with `∂/∂s - β` in place of `∂/∂s`. -/
def LevelOperator.apply {d : ℕ} (L : LevelOperator d) (β : ℝ) (F : LevelSeries d) :
    LevelSeries d := fun r δ k a y =>
  ∑ᶠ x : OperatorExponents d, open Classical in if x.jetPower ≤ δ then
    (∏ i, ((δ - x.jetPower + x.jetOrder) i).descFactorial (x.jetOrder i) : ℕ) *
      MvPolynomial.eval (fun i => (y i : ℂ)) (L x) *
      (shiftedDeriv β)^[x.sOrder] F (r - x.tPower) (δ - x.jetPower + x.jetOrder) (k - x.sPower) a y
  else 0

/-- The operators `L 1, L 2, …` of the equation. The powers of `t` are bounded below. Every power of
`t` and of `η` comes with finitely many terms. `L i` has at most `i` derivatives in `η`, and `L 1`
has no derivative at all. -/
structure IsLevelOperator {d : ℕ} (L : ℕ → LevelOperator d) : Prop where
  bddBelow : ∀ i, ∃ N : ℤ, ∀ x, L i x ≠ 0 → N ≤ x.tPower
  finite : ∀ i r κ, {x | L i x ≠ 0 ∧ x.tPower = r ∧ x.jetPower = κ}.Finite
  jetOrder_le : ∀ i x, L i x ≠ 0 → ∑ j, x.jetOrder j ≤ i
  first : ∀ x, L 1 x ≠ 0 → x.sOrder = 0 ∧ x.jetOrder = 0

/-- The series `F 0, …, F J` solve `(∂/∂s + h - b) F_j = -∑ L_i F_{j-i}`, with `1 ≤ i ≤ j`, up to
the order `J - j` in `η`. The operators are given for the level `b₀`, so that `∂/∂s - (b - b₀)`
takes the place of `∂/∂s` in them. `F 0` does not depend on `s` and has its values at the level `b`.
All functions of `y` are in `H²` with one exponential weight. At `η = 0` all series vanish when the
electron is at the origin. -/
structure IsLevelSolution (mol : Molecule) {d : ℕ} (L : ℕ → LevelOperator d) (b₀ b : ℝ) (J : ℕ)
    (F : ℕ → LevelSeries d) : Prop where
  bddBelow : ∃ N : ℤ, ∀ j ≤ J, ∀ r < N, F j r = 0
  bddAbove : ∀ j ≤ J, ∀ r, ∃ N : ℕ, ∀ δ k a, (N : ℤ) < k ∨ N < a → F j r δ k a = 0
  continuous : ∀ j ≤ J, ∀ r δ k a, Continuous (F j r δ k a)
  weight : ∃ w > 0, ∀ j ≤ J, ∀ r δ k a, IsWeightedH2 w (F j r δ k a)
  leading : ∀ r δ, IsInLevel mol b (F 0 r δ 0 0) ∧ ∀ k a, k ≠ 0 ∨ a ≠ 0 → F 0 r δ k a = 0
  equation : ∀ j ≤ J, ∀ r δ k a, j + ∑ i, δ i ≤ J → ∀ η : R3 → ℝ, IsTest η →
    ∫ y, ((mol.oneElectron η y - b * η y) • F j r δ k a y +
      η y • (shiftedDeriv 0 (F j) r δ k a y +
        ∑ i ∈ Finset.Icc 1 j, (L i).apply (b - b₀) (F (j - i)) r δ k a y)) = 0
  zero : ∀ j ≤ J, ∀ r k a, F j r 0 k a 0 = 0

/-- At `η = 0` the operator `L 1` is `c ((s - t ζ·y)^{-1/2} - ∑ₐ Zₐ (s - t ζ·Rₐ)^{-1/2})`, expanded
in descending powers of `s`. -/
def IsRootOperator (mol : Molecule) {d : ℕ} (ζ : Fin 3 → ℂ) (c : ℂ) (L : LevelOperator d) : Prop :=
  ∀ x, x.jetPower = 0 → L x = open Classical in
    if 0 ≤ x.tPower ∧ x.sPower = -1 - 2 * x.tPower ∧ x.sOrder = 0 ∧ x.jetOrder = 0 then
      MvPolynomial.C (c * ((x.tPower.toNat.centralBinom : ℂ) / 4 ^ x.tPower.toNat)) *
        ((∑ i, MvPolynomial.C (ζ i) * MvPolynomial.X i) ^ x.tPower.toNat -
          MvPolynomial.C (∑ a, mol.charge a * (∑ i, ζ i * mol.position a i) ^ x.tPower.toNat))
    else 0

/-- **The equation at a root.** Let there be a formal solution at the level `b`. For all `n` in an
open set there are orthonormal vectors `e`, `f` perpendicular to `n` and one eigenfunction `A` that
vanishes at the origin, such that for `ζ = e + if` and for `ζ = e - if` the equation has solutions
of every length `J`. The first series is a polynomial in `t` and `1/t`, and its value at some
`t₀ ≠ 0` is a multiple of `A`. -/
def RootSystems : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ b < 0,
    HasGroupSolution mol b ∨ HasSingleSolution mol b →
    ∃ 𝒪 : Set R3, IsOpen 𝒪 ∧ 𝒪.Nonempty ∧ ∀ n ∈ 𝒪, ∃ (e f : R3) (A : R3 → ℂ),
      ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ inner ℝ e f = 0 ∧ inner ℝ e n = 0 ∧ inner ℝ f n = 0 ∧
      IsBoundState mol b A ∧ A 0 = 0 ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ J : ℕ, ∃ (d : ℕ) (L : ℕ → LevelOperator d)
        (F : ℕ → LevelSeries d) (c c' t₀ : ℂ),
        c ≠ 0 ∧ c' ≠ 0 ∧ t₀ ≠ 0 ∧ IsLevelOperator L ∧
        IsRootOperator mol (fun a => e a + s * f a * Complex.I) c (L 1) ∧
        IsLevelSolution mol L b b J F ∧ {r | F 0 r 0 0 0 ≠ 0}.Finite ∧
        ∑ᶠ r : ℤ, t₀ ^ r • F 0 r 0 0 0 = c' • A

/-- The operator `L` without derivatives, with `β^{ν-1} / Γ(ν)` in place of `s^{-ν}`, applied to a
series that does not depend on `s`. -/
def LevelOperator.transform {d : ℕ} (L : LevelOperator d) (β : ℝ) (A : LevelSeries d) (r : ℤ)
    (δ : Fin d →₀ ℕ) (y : R3) : ℂ :=
  ∑ᶠ x : OperatorExponents d, open Classical in if x.jetPower ≤ δ then
    (β : ℂ) ^ (-(x.sPower : ℂ) / 2 - 1) / Complex.Gamma (-(x.sPower : ℂ) / 2) *
      MvPolynomial.eval (fun i => (y i : ℂ)) (L x) * A (r - x.tPower) (δ - x.jetPower) 0 0 y
  else 0

/-- **One jump.** A solution of length `J + 1` at the level `b` gives a solution of length `J` at
every other level `b'`. Its first series is a multiple of the projection of `L 1`, transformed with
`β = b' - b` and applied to the first series at `b`. -/
def OneJump : Prop :=
  ∀ (mol : Molecule) (d : ℕ) (L : ℕ → LevelOperator d) (b₀ b b' : ℝ) (J : ℕ)
    (F : ℕ → LevelSeries d),
    b < 0 → b' < 0 → b' ≠ b → IsLevelOperator L → IsLevelSolution mol L b₀ b (J + 1) F →
    ∃ (G : ℕ → LevelSeries d) (c : ℂ), c ≠ 0 ∧ IsLevelSolution mol L b₀ b' J G ∧
      ∀ r δ, ∑ i, δ i ≤ J → ∃ v, IsLevelPart mol b' ((L 1).transform (b' - b) (F 0) r δ) v ∧
        G 0 r δ 0 0 = c • v

end MolecularGround
