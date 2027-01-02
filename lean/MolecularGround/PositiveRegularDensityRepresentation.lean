module

public import MolecularGround.Joins.Potential
public import MolecularGround.Proofs.FiniteRankVariations
public import MolecularGround.Proofs.OrbitalEquations
public import MolecularGround.Proofs.OrbitalEquationsGiveGround
public import MolecularGround.Proofs.PotentialRegular
public import MolecularGround.Proofs.PotentialUnique
public import MolecularGround.Proofs.RealMatricesSuffice
public import MolecularGround.Proofs.TangentFunctional

open MeasureTheory
open scoped ContDiff

public section
namespace MolecularGround

/-- Every everywhere-positive regular density of at least one electron has a Kohn–Sham
potential in `𝒞₂`, with the stated cusp regularity and uniqueness up to an additive constant.
This result is independent of the interacting ground-state and binding hypotheses. -/
theorem positive_regular_density_representation (mol : Molecule) (N : ℕ) (hN : 1 ≤ N)
    (ρ : R3 → ℝ) (hρ : IsRegularDensity mol N ρ) (hpos : ∀ x, 0 < ρ x) :
    ∃ v : R3 → ℝ, InClosableClass ℂ v ∧ Represents ℂ N v ρ ∧
      IsLocallyBounded (fun x => v x + mol.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ ∧
      ∀ v', InClosableClass ℂ v' → Represents ℂ N v' ρ →
        ∃ c : ℝ, v' =ᵐ[volume] fun x => v x + c := by
  obtain ⟨v, hv, hrep, hvreg, huniq⟩ := exists_unique_potential
    (orbitalEquationsExist tangentFunctional finiteRankVariations)
    potentialRegular orbitalEquationsGiveGround potentialUnique hN hρ hpos
  have realComplexEquivalence := realMatricesSuffice
  refine ⟨v, (realComplexEquivalence v).1.2 hv, ((realComplexEquivalence v).2 hv _ _).2 hrep,
    hvreg.bounded, hvreg.smooth, fun v' hv' hrep' => ?_⟩
  have hv'' := (realComplexEquivalence v').1.1 hv'
  exact huniq v' hv'' (((realComplexEquivalence v').2 hv'' _ _).1 hrep')

end MolecularGround

