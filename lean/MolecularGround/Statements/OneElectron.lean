module

public import MolecularGround.FormalSolutions

/-!
# No formal solution

These statements are about one electron in the field of the nuclei. A formal solution carries its
zero from one level to all levels (`ZeroOnAllLevels`). What functions with an exponential weight do
not show at any level they do not show at all (`Continuum`). So the zero spreads until no
eigenfunction is left (`NoZeroOnAllLevels`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- `u` is zero or an eigenfunction at the level `b`, in its continuous representative. -/
def IsInLevel (mol : Molecule) (b : ℝ) (u : R3 → ℂ) : Prop := u = 0 ∨ IsBoundState mol b u

/-- `v` is the orthogonal projection of `f` onto the eigenspace of the level `b`. -/
def IsLevelPart (mol : Molecule) (b : ℝ) (f v : R3 → ℂ) : Prop :=
  IsInLevel mol b v ∧ ∀ u, IsBoundState mol b u → ∫ y, inner ℂ (u y) (f y - v y) = 0

/-- The functions `P_{b_j} ∂_ζ P_{b_{j-1}} ⋯ P_{b_1} ∂_ζ A` for all finite chains of levels, where
`P_b` is the projection onto the eigenspace of the level `b` and `∂_ζ = ζ · ∇`. -/
inductive IsWord (mol : Molecule) (ζ : Fin 3 → ℂ) (A : R3 → ℂ) : (R3 → ℂ) → Prop
  | base : IsWord mol ζ A A
  | step (b : ℝ) (u v : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (hb : b < 0) (hu : IsWord mol ζ A u)
      (hg : HasH1Gradient u g) (hv : IsLevelPart mol b (fun y => ∑ a, ζ a * g a y) v) :
      IsWord mol ζ A v

/-- `Π` is a linear map that respects the levels, the value at the origin and multiplication by
`ζ · y` between levels. -/
structure IsLevelSymmetry (mol : Molecule) (ζ : Fin 3 → ℂ) (S : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ)) :
    Prop where
  level : ∀ b < 0, ∀ u, IsInLevel mol b u → IsInLevel mol b (S u) ∧ S u 0 = u 0
  commutes : ∀ b < 0, ∀ b' < 0, ∀ (k : ℕ) (u v : R3 → ℂ), IsInLevel mol b u →
    IsLevelPart mol b' (fun y => (∑ a, ζ a * y a) ^ k * u y) v →
    IsLevelPart mol b' (fun y => (∑ a, ζ a * y a) ^ k * S u y) (S v)

/-- What a formal solution at the level `b` gives. For all `n` in an open set there are orthonormal
vectors `e`, `f` perpendicular to `n` and one eigenfunction `A` that vanishes at the origin, such
that the following holds for `ζ = e + if` and for `ζ = e - if`. For every symmetry `Π` with
`Π A ≠ 0`, some nonzero `A₀ = Π u` with an eigenfunction `u` that vanishes at the origin has this
property: all its words vanish at the origin. -/
def HasZeroOnAllLevels (mol : Molecule) (b : ℝ) : Prop :=
  ∃ 𝒪 : Set R3, IsOpen 𝒪 ∧ 𝒪.Nonempty ∧ ∀ n ∈ 𝒪, ∃ (e f : R3) (A : R3 → ℂ),
    ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ inner ℝ e f = 0 ∧ inner ℝ e n = 0 ∧ inner ℝ f n = 0 ∧
    IsBoundState mol b A ∧ A 0 = 0 ∧
    ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ S, IsLevelSymmetry mol (fun a => e a + s * f a * Complex.I) S →
      S A ≠ 0 → ∃ u, IsInLevel mol b u ∧ u 0 = 0 ∧ S u ≠ 0 ∧
        ∀ v, IsWord mol (fun a => e a + s * f a * Complex.I) (S u) v → v 0 = 0

/-- **From one level to all levels.** -/
def ZeroOnAllLevels : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ b < 0,
    HasGroupSolution mol b ∨ HasSingleSolution mol b → HasZeroOnAllLevels mol b

/-- **The continuum.** Let `g₁, …, g_M` in `L²` have compact support, and let `f₁, …, f_M` have an
exponential weight. For each level take the projections `vᵢ` of the `fᵢ`. If `∑ᵢ ⟨gᵢ, vᵢ⟩ = 0` at all
levels, then `∑ᵢ ⟨gᵢ, fᵢ⟩ = 0`. The single products need not vanish. -/
def Continuum : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (M : ℕ) (g f : Fin M → R3 → ℂ) (κ : ℝ),
    (∀ i, MemLp (g i) 2 volume) → (∀ i, HasCompactSupport (g i)) → 0 < κ →
    (∀ i, MemLp (fun y => Real.exp (κ * ‖y‖) • f i y) 2 volume) →
    (∀ b < 0, ∀ v : Fin M → R3 → ℂ, (∀ i, IsLevelPart mol b (f i) (v i)) →
      ∑ i, ∫ y, inner ℂ (g i y) (v i y) = 0) →
    ∑ i, ∫ y, inner ℂ (g i y) (f i y) = 0

/-- **The end at the nuclei.** If some nucleus is not at the origin, the zero cannot spread to all
levels. -/
def NoZeroOnAllLevels : Prop :=
  ∀ (mol : Molecule), (∃ a, mol.position a ≠ 0) → ∀ b < 0, ¬ HasZeroOnAllLevels mol b

end MolecularGround
