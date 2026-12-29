module

public import MolecularGround.Fractional.CutoffComparison
public import MolecularGround.Fractional.Fock
public import MolecularGround.Fractional.SupportingFunctional

/-!
# Real-mean inverse and its callers

The kinetic support, closed-form inverse, competing-minimizer comparison,
and regularity consume different hypotheses. The conditional assembly
makes the missing inputs explicit.
-/

open MeasureTheory
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- Local density hypotheses consumed by the abstract inverse. -/
structure PositiveRegularDensity (N : ℝ) (ρ : R3 → ℝ) : Prop where
  mass_pos : 0 < N
  continuous : Continuous ρ
  positive : ∀ x, 0 < ρ x
  integrable : Integrable ρ
  integral : ∫ x, ρ x = N
  root_gradient : ∃ g, HasH1Gradient (fun x => √(ρ x)) g
  laplacian : ∃ lap, IsWeakLaplacian ρ lap ∧
    ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → lap x ≤ C * ρ x

/-- The inverse result consumed before local potential regularity and uniqueness. The
real kinetic minimizer is the one used in the comparison. -/
structure HasClosedInverse {N : ℝ} (ρ : R3 → ℝ) (γ : DensityMatrix ℝ N)
    (T : ℝ) (v : R3 → ℝ) : Prop where
  least : γ.IsLeastKinetic ρ T
  closable_real : InClosableClass ℝ v
  closable_complex : InClosableClass ℂ v
  ground_real : γ.IsGround v
  complex_witness : ∃ η : DensityMatrix ℂ N, η.IsGround v ∧ η.HasDensity ρ ∧
    HasStationaryDeterminantMixture η v

/-- The real-mass localized comparison, including finite kinetic energy of the
original complex competitor. -/
def CommonFormComparison : Prop :=
  ∀ {N T : ℝ} {ρ w : R3 → ℝ} {X : DensityMatrix ℝ N} {Y : DensityMatrix ℂ N},
    Continuous ρ → InClosableClass ℂ w → X.IsLeastKinetic ρ T →
    Y.HasDensity ρ → Y.IsGround w → (∃ U, Y.HasKineticEnergy U) ∧ X.IsGround w

/-- The physical localization facts needed for transfer to the original
competitor, with no a priori kinetic witness for it. -/
def CommonDensityLocalization : Prop :=
  ∀ {N T E : ℝ} {ρ w : R3 → ℝ} {X : DensityMatrix ℝ N} {Y : DensityMatrix ℂ N},
    Continuous ρ → InClosableClass ℂ w → X.IsLeastKinetic ρ T →
    Y.HasDensity ρ → Y.HasEnergy w E →
    ∃ χ, CommonDensityCutoffs X Y w T E χ

/-- Once the competitor's kinetic witness is recovered, one energy comparison
transfers form minimality to the least-kinetic matrix. -/
def GroundTransfer : Prop :=
  ∀ {N T U F E : ℝ} {ρ w : R3 → ℝ} {X : DensityMatrix ℝ N} {Y : DensityMatrix ℂ N},
    Continuous ρ → InClosableClass ℂ w → X.IsLeastKinetic ρ T →
    Y.HasDensity ρ → Y.IsGround w → Y.HasEnergy w E →
    Y.HasKineticEnergy U → X.HasEnergy w F →
    extendedTrace Y.HasKineticEnergy + extendedTrace (X.HasEnergy w) ≤
      (T : EReal) + (E : EReal) → X.IsGround w

/-- The common-form caller first derives finite kinetic energy and only then
invokes the transfer lemma. -/
theorem commonFormComparison_of_localization
    (localization : CommonDensityLocalization) (transfer : GroundTransfer) :
    CommonFormComparison := by
  intro N T ρ w X Y hc hw hX hY hg
  obtain ⟨E, hE, hmin⟩ := hg
  obtain ⟨χ, hχ⟩ := localization hc hw hX hY hE
  obtain ⟨⟨U, hU⟩, ⟨F, hF⟩, hbound⟩ := finite_traces_of_commonDensityCutoffs hχ
  exact ⟨⟨U, hU⟩, transfer hc hw hX hY ⟨E, hE, hmin⟩ hE hU hF hbound⟩

/-- Continuous representatives of the actual occupied real orbitals,
including one with no zero. -/
def HasRegularOccupiedOrbitals {N : ℝ} (X : DensityMatrix ℝ N) : Prop :=
  ∃ φ : ℕ → R3 → ℝ,
    (∀ i, X.occupation i ≠ 0 → Continuous (φ i) ∧ φ i =ᵐ[volume] X.orbital i) ∧
    ∃ i, X.occupation i ≠ 0 ∧ ∀ x, φ i x ≠ 0

/-- Uniqueness from the common occupied block and the constructed inverse. -/
def CommonGroundUniqueness : Prop :=
  ∀ {N T : ℝ} {ρ v w : R3 → ℝ} {γ : DensityMatrix ℝ N},
    HasClosedInverse ρ γ T v → HasRegularOccupiedOrbitals γ →
    InClosableClass ℂ w → γ.IsGround w → ∃ c : ℝ, w =ᵐ[volume] fun x => v x + c

end MolecularGround.Fractional
