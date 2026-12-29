module

public import MolecularGround.Fractional.OrbitalEquations
public import MolecularGround.Fractional.LeastKinetic
public import MolecularGround.Fractional.PhysicalLocalization
public import MolecularGround.Fractional.CommonGroundUniqueness
public import MolecularGround.Fractional.UnfilledFunctional
public import MolecularGround.Fractional.LocalEquationsGiveGround
public import MolecularGround.Fractional.CountableDeterminantMixture
public import MolecularGround.Fractional.LowestOrbitalSign
public import MolecularGround.Fractional.GroundStateTransform
public import MolecularGround.Fractional.TrimerStatements

/-!
# Conditional assembly of the fractional molecular claims

The hypotheses of each theorem name the open analysis used by that
claim. The integer-mass theorem and its Comparator targets are separate.
-/

open MeasureTheory
open scoped ContDiff ENNReal

public section

namespace MolecularGround.Fractional

/-- Attainment and the bound-support statement are separate consequences of the
supporting secant. -/
theorem physical_attainment_of_secant {mol : Molecule} {N : ℝ}
    (hN : 0 < N ∧ N ≤ totalCharge mol)
    (attain : 0 < N ∧ N ≤ totalCharge mol →
      ∃ (Γ : FockEnsemble) (E : ℝ), Γ.IsGround mol N ∧ Γ.HasEnergy mol N E ∧
        (E : EReal) = integerEnergyEnvelope mol N)
    (contactSupport : ∀ Γ : FockEnsemble, Γ.IsGround mol N → HasBoundSupport Γ mol) :
    PhysicalAttainment mol N :=
  ⟨attain hN, contactSupport⟩

/-- A positive regular density supplies the zero-gauge equations, the
closed inverse and a locally nonvanishing orbital of the same matrix. -/
theorem PositiveRegularDensity.exists_closedInverse {N : ℝ} {ρ : R3 → ℝ}
    (hρ : PositiveRegularDensity N ρ) :
    ∃ (X : DensityMatrix ℝ N) (T : ℝ) (v : R3 → ℝ)
      (g : ℕ → Fin 3 → R3 → ℝ) (F : Finset ℕ) (ε : ℕ → ℝ) (i : ℕ),
      SolvesLocalPotentialEquations ρ v X T g F ε ∧ HasClosedInverse ρ X T v ∧
      X.occupation i ≠ 0 ∧ ∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ ‖X.orbital i x‖ := by
  obtain ⟨ds, hs⟩ := hρ.root_gradient
  obtain ⟨γ, T, ℓ, hℓ⟩ := exists_realMean_support hρ.continuous hρ.positive
    hρ.integrable hρ.integral hs
  obtain ⟨q, hq⟩ := exists_supportedEnergyForm hρ.continuous hρ.positive hs hℓ
  obtain ⟨X, F, ε, hequations⟩ := exists_zeroGaugeOrbitals hρ.mass_pos hℓ hq
  obtain ⟨data⟩ := exists_unfilledFunctionalData hρ.continuous hρ.positive hs hℓ hequations
  obtain ⟨l, hl, hUpper⟩ := hρ.laplacian
  obtain ⟨v, hvLoc, hvUpper, hvFunctional⟩ :=
    data.exists_localPotential hρ.continuous hρ.positive hequations hq hl hUpper
  obtain ⟨g, hvEquations⟩ := hequations.toLocalPotentialEquations hρ.continuous hρ.positive hs
    hvLoc hq.formula hvFunctional
  obtain ⟨i, hi, _, _, hsol, hball⟩ :=
    hvEquations.exists_positive_lowest hρ.continuous hρ.mass_pos hvUpper
  have hcompact (K : Set R3) (hK : IsCompact K) :
      ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ ‖X.orbital i x‖ := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨m, hm, hbound⟩ := hball (R + 1)
    exact ⟨m, hm, hbound.mono fun x hx hxK => hx ((hR x hxK).trans_lt (lt_add_one R))⟩
  have hv := hvEquations.closedInverse hρ.continuous
    (groundStateTransform_inClosableClass hsol hvLoc hcompact) X.toComplex.hasDeterminantMarginals
  exact ⟨X, T, v, g, F, ε, i, hvEquations, hv, hi, hball⟩

/-- The regular closed inverse represents the given density. Comparison
recovers finite kinetic energy before applying common-ground uniqueness. -/
theorem HasClosedInverse.physicalRepresentation {mol : Molecule} {N T : ℝ}
    {ρ r v : R3 → ℝ} {X : DensityMatrix ℝ N} (h : HasClosedInverse r X T v)
    (hae : r =ᵐ[volume] ρ) (hc : Continuous r) (hp : ∀ x, 0 < r x)
    (horbitals : HasRegularOccupiedOrbitals X) (hreg : IsRegularPotential mol v) :
    PhysicalRepresentation mol N ρ := by
  refine ⟨r, v, hae, hc, hp, h.closable_complex, h.complex_witness,
    hreg.bounded, hreg.smooth, ?_⟩
  intro w hw Y hd hg
  obtain ⟨hK, hX⟩ := commonFormComparison hc hw h.least hd hg
  exact ⟨hK, commonGroundUniqueness h horbitals hw hX⟩

/-- Conditional real-mean representation of a physical minimizing density. -/
theorem physical_representation_of_leaves {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ}
    {Γ : FockEnsemble}
    (hN : 0 < N ∧ N ≤ totalCharge mol)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ)
    (physicalDensity : 0 < N ∧ N ≤ totalCharge mol → Γ.IsGround mol N → Γ.HasDensity ρ →
      ∃ ρ' : R3 → ℝ, ρ' =ᵐ[volume] ρ ∧ PositiveRegularDensity N ρ')
    (regularity : ∀ {ρ'} {X : DensityMatrix ℝ N} {T : ℝ} {v : R3 → ℝ}
      {g : ℕ → Fin 3 → R3 → ℝ} {F : Finset ℕ} {ε : ℕ → ℝ} {i : ℕ},
      ρ' =ᵐ[volume] ρ → PositiveRegularDensity N ρ' →
      SolvesLocalPotentialEquations ρ' v X T g F ε → HasClosedInverse ρ' X T v →
      X.occupation i ≠ 0 → (∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ ‖X.orbital i x‖) →
        ∃ v' : R3 → ℝ, v' =ᵐ[volume] v ∧ HasClosedInverse ρ' X T v' ∧
          HasRegularOccupiedOrbitals X ∧
          IsLocallyBounded (fun x => v' x + mol.potential x) ∧
          ContDiffOn ℝ ∞ v' (Set.range mol.position)ᶜ) :
    PhysicalRepresentation mol N ρ := by
  obtain ⟨ρ', hae, hρ⟩ := physicalDensity hN ground density
  obtain ⟨X, T, v, g, F, ε, i, hvEquations, hv, hi, hball⟩ := hρ.exists_closedInverse
  obtain ⟨v', _, hv', horbitals, hbounded, hsmooth⟩ := regularity hae hρ hvEquations hv hi hball
  exact hv'.physicalRepresentation (mol := mol) hae hρ.continuous hρ.positive horbitals
    ⟨hbounded, hsmooth⟩

/-- The trimer's physical exposure and the cutoff obstruction use the same witnesses.
The obstruction is known on the common parameter window of the chosen family. -/
theorem uniform_trimer_of_class_inclusions
    (family : ∃ D₀ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
      ∀ (D : ℝ), D₀ < D → ∀ g : EquilateralTrimer D,
        ∃ (neutral : State g.molecule 3) (ion : State g.molecule 2)
          (ρ₃ ρ₂ : R3 → ℝ),
          g.IsNeutralMember neutral ∧ g.IsIonSinglet ion ∧
          StateHasDensity neutral ρ₃ ∧ StateHasDensity ion ρ₂ ∧
          ∀ t : ℝ, 0 < t → t < t₀ →
            ∃ Γ : FockEnsemble,
              Γ.IsTrimerMixture neutral ion t ∧ Γ.IsGround g.molecule (3 - t) ∧
              Γ.HasDensity (fun x => (1 - t) * ρ₃ x + t * ρ₂ x) ∧
              (∀ n : ℕ, Γ.blockWeight n =
                if n = 2 then ENNReal.ofReal t else if n = 3 then ENNReal.ofReal (1 - t) else 0) ∧
              ∀ v : R3 → ℝ, Represents (3 - t) v (fun x => (1 - t) * ρ₃ x + t * ρ₂ x) →
                ¬ InInfinitesimalClass v)
    (kato : ∀ v, InGlobalKatoClass v → InInfinitesimalClass v)
    (lieb : ∀ v, InLiebClass v → InInfinitesimalClass v) :
    UniformTrimerObstruction := by
  obtain ⟨D₀, t₀, ht₀, ht₁, hfamily⟩ := family
  refine ⟨D₀, t₀, ht₀, ht₁, ?_⟩
  intro D hD g
  obtain ⟨s, ion, ρ₃, ρ₂, hs, hi, hd₃, hd₂, hmixtures⟩ := hfamily D hD g
  refine ⟨s, ion, ρ₃, ρ₂, hs, hi, hd₃, hd₂, ?_⟩
  intro t ht hsmall
  obtain ⟨Γ, hm, hg, hd, hw, hexclude⟩ := hmixtures t ht hsmall
  refine ⟨Γ, hm, hg, hd, hw, ?_⟩
  intro v hv
  have h := hexclude v hv
  exact ⟨h, fun hk => h (kato v hk), fun hl => h (lieb v hl)⟩

end MolecularGround.Fractional
