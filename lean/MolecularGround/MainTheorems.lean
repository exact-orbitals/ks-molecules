module

public import MolecularGround.Joins.Density
public import MolecularGround.Joins.Descent
public import MolecularGround.Joins.FormalSolutions
public import MolecularGround.Joins.Potential
public import MolecularGround.Analysis.OneElectronLevels
public import MolecularGround.Analysis.CommonWeight
public import MolecularGround.Proofs.Binding
public import MolecularGround.Proofs.CompleteEscape
public import MolecularGround.Proofs.ConeExpansion
public import MolecularGround.Proofs.Continuum
public import MolecularGround.Proofs.DensityRegular
public import MolecularGround.Proofs.EscapeExists
public import MolecularGround.Proofs.FastContinuation
public import MolecularGround.Proofs.FiniteRankVariations
public import MolecularGround.Proofs.GroupFromOne
public import MolecularGround.Proofs.IonAtInfinity
public import MolecularGround.Proofs.KernelEstimate
public import MolecularGround.Proofs.LocalCompactness
public import MolecularGround.Proofs.NoZeroOnAllLevels
public import MolecularGround.Proofs.OneJump
public import MolecularGround.Proofs.OrbitalEquations
public import MolecularGround.Proofs.OrbitalEquationsGiveGround
public import MolecularGround.Proofs.PotentialRegular
public import MolecularGround.Proofs.PotentialUnique
public import MolecularGround.Proofs.RealMatricesSuffice
public import MolecularGround.Proofs.ReducedInverse
public import MolecularGround.Proofs.RootSystems
public import MolecularGround.Proofs.SingleFromTwo
public import MolecularGround.Proofs.SlowVariation
public import MolecularGround.Proofs.SmallCases
public import MolecularGround.Proofs.StayingEstimate
public import MolecularGround.Proofs.TangentFunctional
public import MolecularGround.Proofs.WeightedIdentity
public import MolecularGround.Proofs.ZeroOnAllLevels

/-!
# The main theorems

The first three theorems are about the ground states themselves: one exists (`exists_ground_state`),
the ground states span a space of finite dimension (`ground_states_finite`), and all decay
exponentially at one common rate (`ground_states_decay`). `ground_density_representation` gives the
potential of a ground density.

All of them assume that the ground-state energy of `n + 1` electrons is below that of `n` electrons.
This is impossible without a nucleus, since then all these energies are zero.
-/

open MeasureTheory
open scoped ContDiff

public section

namespace MolecularGround

/-- Below the ionization threshold a molecule with `n + 1` electrons has a ground state. -/
theorem exists_ground_state (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) : ∃ s : State mol (n + 1), s.IsGround :=
  (binding localCompactness mol n h).1

/-- Below the ionization threshold the ground states of a molecule span a space of finite dimension:
for some `d` no `d` ground states are orthonormal. -/
theorem ground_states_finite (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ d : ℕ, ∀ s : Fin d → State mol (n + 1), (∀ i, (s i).IsGround) →
      ¬ ∀ i j, ∑ σ, ∫ x, inner ℂ ((s i).ψ σ x) ((s j).ψ σ x) = if i = j then 1 else 0 :=
  (binding localCompactness mol n h).2.1

/-- Below the ionization threshold all ground states of a molecule decay exponentially, with one
common rate. -/
theorem ground_states_decay (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ b > 0, ∀ s : State mol (n + 1), s.IsGround →
      ∀ σ, MemLp (fun x => Real.exp (b * ‖x‖) • s.ψ σ x) 2 volume :=
  (binding localCompactness mol n h).2.2.2

/-- **Every ground density of a molecule has a Kohn–Sham potential.** Take finitely many fixed
nuclei and `n + 1` electrons whose ground-state energy is below that of `n` electrons. Let `ρ` be
the density of a ground state, pure or mixed. Then `ρ` has a continuous representative, positive at
every point, and there is a potential `v` in the class `𝒞₂` for which some minimizer of the energy
of `n + 1` noninteracting electrons has the density `ρ` and finite kinetic energy. The sum of `v`
and the potential of the nuclei is locally bounded, and `v` is smooth off the nuclei. Among all
potentials in `𝒞₂` that represent `ρ` in this way, `v` is unique up to a constant. -/
theorem ground_density_representation (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) (ρ : R3 → ℝ)
    (hρ : IsGroundDensity mol (n + 1) ρ) :
    ∃ ρ' v : R3 → ℝ, ρ' =ᵐ[volume] ρ ∧ Continuous ρ' ∧ (∀ x, 0 < ρ' x) ∧
      InClosableClass ℂ v ∧ Represents ℂ (n + 1) v ρ' ∧
      IsLocallyBounded (fun x => v x + mol.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ ∧
      ∀ v', InClosableClass ℂ v' → Represents ℂ (n + 1) v' ρ' →
        ∃ c : ℝ, v' =ᵐ[volume] fun x => v x + c := by
  -- shared statements
  have compact := localCompactness
  have levels := oneElectronLevels compact
  have inverse := reducedInverse compact
  have identity := weightedIdentity
  have bound := binding compact
  -- removing electrons
  have escape := escapeExists identity
  have staying := stayingEstimate identity
  have slow := slowVariation identity
  have ion := ionAtInfinity staying slow compact
  have weight := commonWeight escape ion levels
  have kernel := kernelEstimate identity compact
  have expansion := coneExpansion identity compact staying slow weight kernel
  have complete := noCompleteEscape fastContinuation
  have formal := zero_gives_formal_solution (groupFromOne escape ion expansion)
    (singleFromTwo escape ion complete levels inverse expansion)
  -- one electron
  have none := no_formal_solution
    (zeroOnAllLevels levels inverse (rootSystems levels inverse) (oneJump levels inverse))
    (noZeroOnAllLevels (continuum compact inverse levels) levels inverse)
  -- the density
  obtain ⟨ρ', hae, hreg, hpos⟩ := exists_positive_representative bound groundDensityRegular
    (noZeroInSmallCases bound escape ion) (descent escape ion complete) formal none h hρ
  -- the potential
  obtain ⟨v, hv, hrep, hvreg, huniq⟩ := exists_unique_potential
    (orbitalEquationsExist tangentFunctional finiteRankVariations)
    potentialRegular orbitalEquationsGiveGround potentialUnique n.succ_pos hreg hpos
  have real := realMatricesSuffice
  refine ⟨ρ', v, hae, hreg.locallyLipschitz.continuous, hpos, (real v).1.2 hv,
    ((real v).2 hv _ _).2 hrep, hvreg.bounded, hvreg.smooth, fun v' hv' hrep' => ?_⟩
  have hv'' := (real v').1.1 hv'
  exact huniq v' hv'' (((real v').2 hv'' _ _).1 hrep')

end MolecularGround
