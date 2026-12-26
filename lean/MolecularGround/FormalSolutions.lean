module

public import MolecularGround.Eigenvectors

/-!
# Formal solutions

`k` electrons, the *tags*, move away from the nuclei at the positions `X`, and one electron stays at
`y`. A formal solution is a series in powers of `1/|X|` with logarithms that solves their equation
order by order. It depends on a real parameter `λ` through a phase `κ`.

This file is the border between the part of the proof about `n` electrons and the part about one
electron.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-- The operator `h = -½Δ - V` of one electron, on test functions. -/
def Molecule.oneElectron (mol : Molecule) (η : R3 → ℝ) (y : R3) : ℝ :=
  -(1 / 2) * Δ η y - mol.potential y * η y

/-- `u` is an eigenfunction of one electron with the energy `b`, in its continuous
representative. -/
structure IsBoundState (mol : Molecule) (b : ℝ) (u : R3 → ℂ) : Prop where
  ne_zero : u ≠ 0
  continuous : Continuous u
  memLp : MemLp u 2 volume
  equation : ∀ η : R3 → ℝ, IsTest η → ∫ y, (mol.oneElectron η y - b * η y) • u y = 0

/-- The sum `Z` of the nuclear charges. -/
def Molecule.totalCharge (mol : Molecule) : ℝ := ∑ a, mol.charge a

/-- The exponent `γ` of `k` tags of rate `D` when `q` electrons stay. It depends only on the
direction of `X`. -/
def tagExponent (mol : Molecule) (q : ℕ) {k : ℕ} (D : ℝ) (X : Config k) : ℝ :=
  (3 * (k : ℝ) - 1) / 2 + ‖X‖ / D * (-(mol.totalCharge - q) * ∑ i, 1 / ‖pos X i‖ +
    ∑ i, ∑ j, if i < j then 1 / dist (pos X i) (pos X j) else 0)

/-- The part of degree `-(h + 1)` in `x` of `1/|x - z|`, for `x` far away. In `z` it is a polynomial
of degree `h`. -/
def multipole (h : ℕ) (x z : R3) : ℝ :=
  iteratedDeriv h (fun s : ℝ => 1 / ‖x - s • z‖) 0 / h.factorial

/-- The part of degree `-(h + 1)` in `X` of the Coulomb energy of the tags at `X`: attraction by the
nuclei, repulsion by the `q` electrons at `y` and by each other. -/
def Molecule.tagMultipole (mol : Molecule) {k q : ℕ} (h : ℕ) (X : Config k) (y : Fin q → R3) : ℝ :=
  ∑ i, (∑ j, multipole h (pos X i) (y j) -
      ∑ a, mol.charge a * multipole h (pos X i) (mol.position a)) +
    if h = 0 then ∑ i, ∑ j, if i < j then 1 / dist (pos X i) (pos X j) else 0 else 0

/-- The part of degree `-p` in `X`, for `p ≥ 1`, of the operator
`e^{D|X|} (-½Δ_X + ½D² + W(X, y)) e^{-D|X|}`, where `W` is the Coulomb energy of the tags. It acts
on functions of `X`. -/
def Molecule.tagOperator (mol : Molecule) {k q : ℕ} (D : ℝ) (p : ℕ) (y : Fin q → R3)
    (f : Config k → ℂ) (X : Config k) : ℂ :=
  mol.tagMultipole (p - 1) X y • f X +
    (if p = 1 then D • (‖X‖⁻¹ • fderiv ℝ f X X + ((3 * (k : ℝ) - 1) / (2 * ‖X‖)) • f X) else 0) -
    if p = 2 then (1 / 2 : ℝ) • Δ f X else 0

/-- The term `|X|^{p-γ} b(log |X|, X)` of a series in the powers of `|X|`, where `γ` depends only on
the direction of `X`. The number `l` is added to the logarithm, which rescales `X`: up to the factor
`e^{lp}` this is the term at `e^l X`. -/
def seriesTerm {k : ℕ} (γ : Config k → ℝ) (p : ℤ) (b : ℝ → Config k → ℂ) (l : ℝ) (X : Config k) :
    ℂ :=
  (Real.exp (-(l * γ X)) * ‖X‖ ^ (p - γ X)) • b (l + Real.log ‖X‖) X

/-- A formal solution of `k` tags with the rate `D`, the level `e` and the phase `κ`, for the
directions in the open cone `𝒞`. The coefficient `b i` depends on `log |X|`, on `λ`, on the
direction of `X` and on `y`. -/
structure IsFormalSolution (mol : Molecule) {k : ℕ} (D e : ℝ) (𝒞 : Set (Config k))
    (κ : Config k → ℝ) (b : ℕ → ℝ → ℝ → Config k → R3 → ℂ) : Prop where
  /-- Each coefficient is a polynomial in the logarithm and in `λ`, smooth in the direction, with
  values in a finite-dimensional space of functions of `y`. These functions are in `H²` with an
  exponential weight. -/
  finite : ∀ i, ∃ w > 0, ∃ (N : ℕ) (u : Fin N → R3 → ℂ)
    (c : Fin N → Fin N → Fin N → Config k → ℂ),
    (∀ j, Continuous (u j) ∧ IsWeightedH2 w (u j)) ∧
    (∀ j p q, ContDiffOn ℝ ∞ (c j p q) 𝒞 ∧
      ∀ t : ℝ, 0 < t → ∀ X ∈ 𝒞, c j p q (t • X) = c j p q X) ∧
    ∀ (l lam : ℝ), ∀ X ∈ 𝒞, ∀ y,
      b i l lam X y = ∑ j, ∑ p : Fin N, ∑ q : Fin N,
        ((l ^ (p : ℕ) * lam ^ (q : ℕ) : ℝ) • c j p q X) * u j y
  /-- The first coefficient is an eigenfunction at the level `e`, free of the logarithm and of
  `λ`. -/
  leading : ∀ X ∈ 𝒞, IsBoundState mol e (b 0 0 0 X) ∧ ∀ l lam, b 0 l lam X = b 0 0 0 X
  /-- All coefficients vanish when the electron that stays is at the origin. -/
  zero : ∀ i l lam, ∀ X ∈ 𝒞, b i l lam X 0 = 0
  /-- The series `e^{-D|X| + λκ} |X|^{-γ} ∑ᵢ |X|⁻ⁱ bᵢ(log |X|, λ, X)(y)`, where `γ` is the exponent
  of the tags, solves the equation of the tags and the electron at `y` order by order. The equation
  is tested against `η` in the variable `y`. -/
  equation : ∀ (J : ℕ) (l lam : ℝ) (η : R3 → ℝ), IsTest η → ∀ X ∈ 𝒞,
    let term (i : ℕ) (y : R3) : Config k → ℂ :=
      seriesTerm (tagExponent mol 1 D) (-i) (fun l X => Real.exp (lam * κ X) • b i l lam X y) l
    ∫ y, ((mol.oneElectron η y - e * η y) • term J y X +
      η y • ∑ i ∈ Finset.range J, mol.tagOperator D (J - i) (fun _ : Fin 1 => y) (term i y) X) = 0

/-- The Coulomb phase of a single tag of rate `d` in the direction of `x`, in the field of `m`
electrons that left before it at the rate `D` in the direction of `X`. -/
def outerPhase {m : ℕ} (D d : ℝ) (X : Config m) (x : Config 1) : ℝ :=
  ∑ i, 1 / ‖(D / ‖X‖) • pos X i - (d / ‖x‖) • pos x 0‖

/-- The first form: at least two tags leave together, and the phase is their exponent. -/
def HasGroupSolution (mol : Molecule) (e : ℝ) : Prop :=
  ∃ (k : ℕ) (D : ℝ) (𝒞 : Set (Config k)) (b : ℕ → ℝ → ℝ → Config k → R3 → ℂ),
    2 ≤ k ∧ 0 < D ∧ IsDirectionCone 𝒞 ∧ IsFormalSolution mol D e 𝒞 (tagExponent mol 1 D) b

/-- The second form: a single tag of rate `d` leaves after `m` other electrons of rate `D`. There is
one level for an open set `𝒲` of pairs of directions, and one formal solution of the tag for each
outer direction. The phase has no critical point. -/
def HasSingleSolution (mol : Molecule) (e : ℝ) : Prop :=
  ∃ (m : ℕ) (D d : ℝ) (𝒲 : Set (Config m × Config 1)),
    1 ≤ m ∧ 0 < D ∧ 0 < d ∧ IsOpen 𝒲 ∧ 𝒲.Nonempty ∧
    (∀ s t : ℝ, 0 < s → 0 < t → ∀ p ∈ 𝒲, (s • p.1, t • p.2) ∈ 𝒲) ∧
    (∀ p ∈ 𝒲, IsSeparated p.1 ∧ IsSeparated p.2 ∧
      (∀ i, (D / ‖p.1‖) • pos p.1 i ≠ (d / ‖p.2‖) • pos p.2 0) ∧
      fderiv ℝ (outerPhase D d p.1) p.2 ≠ 0) ∧
    ∀ p ∈ 𝒲, ∃ b, IsFormalSolution mol d e {x | (p.1, x) ∈ 𝒲} (outerPhase D d p.1) b

end MolecularGround
