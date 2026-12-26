module

public import MolecularGround.FormalSolutions

/-!
# The density half: what a ground density satisfies

Six statements give the properties of a ground density that the potential half uses. The density is
regular (`GroundDensityRegular`). A zero of the density is a zero of a ground state. For one or two
electrons, and for a single nucleus at the point itself, there is no zero (`NoZeroInSmallCases`).
Otherwise electrons are removed until one or two are left (`Descent`), the last removal gives a
formal solution (`ZeroGivesFormalSolution`), and there is none (`NoFormalSolution`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-- `g` is the Laplacian of `ρ` in the sense of distributions. -/
structure IsWeakLaplacian (ρ g : R3 → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrable g volume
  weak : ∀ η : R3 → ℝ, IsTest η → ∫ x, ρ x * Δ η x = ∫ x, g x * η x

/-- The properties of a density of `N` electrons that the potential half uses, apart from strict
positivity. -/
structure IsRegularDensity (mol : Molecule) (N : ℕ) (ρ : R3 → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ
  integral : ∫ x, ρ x = N
  locallyLipschitz : LocallyLipschitz ρ
  sqrt_memH1 : ∃ g, HasH1Gradient (fun x => √(ρ x)) g
  laplacian : ∃ g, IsWeakLaplacian ρ g ∧ IsLocallyBounded fun x => g x + 4 * mol.potential x * ρ x
  smooth : ContDiffOn ℝ ∞ ρ (Set.range mol.position)ᶜ

/-- **Binding.** Below the ionization threshold ground states exist, no more than finitely many are
orthonormal, and all are localized eigenvectors with one common exponential weight. -/
def Binding : Prop :=
  ∀ (mol : Molecule) (n : ℕ), groundEnergy mol (n + 1) < groundEnergy mol n →
    (∃ s : State mol (n + 1), s.IsGround) ∧
    (∃ d : ℕ, ∀ s : Fin d → State mol (n + 1), (∀ i, (s i).IsGround) →
      ¬ ∀ i j, ∑ σ, ∫ x, inner ℂ ((s i).ψ σ x) ((s j).ψ σ x) = if i = j then 1 else 0) ∧
    (∀ s : State mol (n + 1), s.IsGround → IsLocalizedEigenvector mol s.energy s.ψ) ∧
    ∃ b > 0, ∀ s : State mol (n + 1), s.IsGround →
      ∀ σ, MemLp (fun x => Real.exp (b * ‖x‖) • s.ψ σ x) 2 volume

/-- **Regularity.** Below the ionization threshold every ground density has a regular
representative. -/
def GroundDensityRegular : Prop :=
  ∀ (mol : Molecule) (n : ℕ), groundEnergy mol (n + 1) < groundEnergy mol n →
    ∀ ρ, IsGroundDensity mol (n + 1) ρ → ∃ ρ', ρ' =ᵐ[volume] ρ ∧ IsRegularDensity mol (n + 1) ρ'

/-- **Small cases.** A ground state of one or two electrons has no zero, and neither has a ground
state in the field of one nucleus at the position of this nucleus. -/
def NoZeroInSmallCases : Prop :=
  ∀ (mol : Molecule) (n : ℕ), groundEnergy mol (n + 1) < groundEnergy mol n →
    ∀ s : State mol (n + 1), s.IsGround → ∀ p, (n + 1 ≤ 2 ∨ ∀ a, mol.position a = p) →
      ¬ VanishesAt p s.ψ

/-- **Descent.** If a localized eigenvector of at least three electrons has a zero, then so has one
from which all electrons but one or two leave. -/
def Descent : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n : ℕ) (E : ℝ) (Ψ : Spins n → Config n → ℂ) (p : R3),
    3 ≤ n → IsLocalizedEigenvector mol E Ψ → VanishesAt p Ψ →
    ∃ (n' m q : ℕ) (E' D : ℝ) (Ψ' : Spins n' → Config n' → ℂ) (e : Division n' m q)
      (𝒞 : Set (Config m)),
      3 ≤ n' ∧ IsLocalizedEigenvector mol E' Ψ' ∧ VanishesAt p Ψ' ∧ IsEscape Ψ' e D 𝒞 ∧
        (q = 1 ∨ q = 2)

/-- **One formal solution.** A localized eigenvector of at least three electrons that vanishes at
the origin, and from which all electrons but one or two leave, gives a formal solution at some
level of one electron. -/
def ZeroGivesFormalSolution : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n m q : ℕ) (E D : ℝ) (Ψ : Spins n → Config n → ℂ)
    (e : Division n m q) (𝒞 : Set (Config m)),
    3 ≤ n → IsLocalizedEigenvector mol E Ψ → VanishesAt 0 Ψ → IsEscape Ψ e D 𝒞 →
    (q = 1 ∨ q = 2) → ∃ b < 0, HasGroupSolution mol b ∨ HasSingleSolution mol b

/-- **No formal solution.** If some nucleus is not at the origin, then no level of one electron has
a formal solution. -/
def NoFormalSolution : Prop :=
  ∀ (mol : Molecule), (∃ a, mol.position a ≠ 0) → ∀ b < 0,
    ¬ HasGroupSolution mol b ∧ ¬ HasSingleSolution mol b

end MolecularGround
