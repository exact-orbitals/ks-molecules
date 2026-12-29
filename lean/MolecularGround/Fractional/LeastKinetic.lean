module

public import MolecularGround.Analysis.LeastKinetic
public import MolecularGround.Fractional.NearbyTrials

/-!
# Least kinetic energy at real trace

The provider's limit theorem for symmetric factors requires no
integer electron count. The limit factor recovers the trace of the
prescribed density.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround.Fractional

/-- **The least kinetic energy is attained.** -/
theorem exists_least_kineticEnergy {N : ℝ} {ρ : R3 → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hN : ∫ x, ρ x = N)
    (hne : ∃ (γ : DensityMatrix ℝ N) (T : ℝ), γ.HasDensity ρ ∧ γ.HasKineticEnergy T) :
    ∃ (γ : DensityMatrix ℝ N) (T : ℝ), γ.HasDensity ρ ∧ γ.HasKineticEnergy T ∧
      ∀ (γ' : DensityMatrix ℝ N) (T' : ℝ), γ'.HasDensity ρ → γ'.HasKineticEnergy T' → T ≤ T' := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let S : Set ℝ := {T | ∃ γ : DensityMatrix ℝ N, γ.HasDensity ρ ∧ γ.HasKineticEnergy T}
  have hS : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro T ⟨γ, -, g, -, h⟩
    exact h.nonneg fun i => mul_nonneg (γ.occupation_nonneg i) (by positivity)
  have hS' : S.Nonempty := by
    obtain ⟨γ, T, h1, h2⟩ := hne
    exact ⟨T, γ, h1, h2⟩
  obtain ⟨T, -, hT, hTS⟩ := exists_seq_tendsto_sInf hS' hS
  choose γ h1 h2 using hTS
  choose U G h3 h4 using fun k => (γ k).exists_factor (h1 k) (h2 k)
  obtain ⟨V, K, h5⟩ := exists_factor_limit hρ hρ0 h3 hT h4
  obtain ⟨γ', T', h6, h7, h8⟩ := exists_densityMatrix_of_factor h5 hN
  exact ⟨γ', T', h6, h7, fun γ'' T'' h9 h10 => h8.trans (csInf_le hS ⟨γ'', h9, h10⟩)⟩


/-- A positive continuous density with finite square-root kinetic energy has a
least-kinetic real-trace matrix and a support against mass-changing trials. -/
theorem exists_realMean_support {N : ℝ} {ρ : R3 → ℝ}
    (hc : Continuous ρ) (hp : ∀ x, 0 < ρ x) (hi : Integrable ρ)
    (hN : ∫ x, ρ x = N) {ds : Fin 3 → R3 → ℝ}
    (hs : HasH1Gradient (fun x => √(ρ x)) ds) :
    ∃ (γ : DensityMatrix ℝ N) (T : ℝ) (ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ),
      SupportsKineticEnergy ρ γ T ℓ := by
  have nearby := hasNearbyTrials_of_rootGradient hc hp hi hN hs
  have htrial : ∃ (γ : DensityMatrix ℝ N) (T : ℝ), γ.HasDensity ρ ∧ γ.HasKineticEnergy T := by
    obtain ⟨C, hC⟩ := nearby
    obtain ⟨M, U, η, hd, hk, _⟩ := hC 0 0 (.const ρ 0) (by simp [variationSize])
    have hd' : η.HasDensity ρ := by simpa using hd
    have hM := (η.integral_density hd').symm.trans hN
    subst M
    exact ⟨η, U, hd', hk⟩
  obtain ⟨γ, T, hd, hk, hmin⟩ := exists_least_kineticEnergy hi (fun x => (hp x).le) hN htrial
  obtain ⟨ℓ, hℓ⟩ := exists_supportingFunctional (fun x => (hp x).le)
    hi.aestronglyMeasurable hN ⟨hd, hk, hmin⟩ nearby canMixKineticTrials
  exact ⟨γ, T, ℓ, hℓ⟩

end MolecularGround.Fractional
