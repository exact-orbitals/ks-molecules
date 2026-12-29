module

public import MolecularGround.Fractional.TrimerInfinitesimalClosable

open MeasureTheory

public section
namespace MolecularGround.Fractional

/-- Real zero-gauge equations and the closed inverse for the same physical density. -/
theorem exists_real_zeroGauge_physical_inverse {mol : Molecule} {N : ℝ}
    {ρ : R3 → ℝ} {Γ : FockEnsemble} (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) :
    ∃ (r v : R3 → ℝ) (X : DensityMatrix ℝ N) (T : ℝ)
      (d : ℕ → Fin 3 → R3 → ℝ) (F : Finset ℕ) (ε : ℕ → ℝ),
      r =ᵐ[volume] ρ ∧ PositiveRegularDensity N r ∧
      SolvesLocalPotentialEquations r v X T d F ε ∧ HasClosedInverse r X T v ∧
      HasRegularOccupiedOrbitals X ∧
      ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C := by
  have hformal := zeroGivesFormalSolution_iff_actualTwoStay.mpr
    (twoStayGivesFormalSolution_of_singleFromTwo
      (singleFromTwo_of_pairZero
        (noCompleteEscapeAtPairZero_of_noCompleteEscape noCompleteEscape_verified)))
  obtain ⟨r, hae, hρ, hLip, hSmooth, lap, hLap, hLapBound⟩ :=
    FockEnsemble.exists_regularPhysicalDensity_representative hN hZ
      noZeroInSmallCases_of_variationalEnergy
      (descent_of_noCompleteEscape noCompleteEscape_verified) hformal
      noFormalSolution_verified ground density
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
  obtain ⟨_, _, _, horbitals, _⟩ :=
    hvEquations.regular_closedInverse hv hρ hLip hSmooth hLap hLapBound
  exact ⟨r, v, X, T, g, F, ε, hae, hρ, hvEquations, hv, horbitals, hvUpper⟩

namespace EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The real zero-gauge inverse inherits the symmetry and infinitesimal
form bound of a representative of the mirror-invariant density. -/
theorem exists_even_real_zeroGauge_physical_inverse {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {Γ : FockEnsemble} {ρ w : R3 → ℝ}
    (ground : Γ.IsGround g.molecule (3 - t)) (density : Γ.HasDensity ρ)
    (heven : ρ ∘ g.reflect =ᵐ[volume] ρ) (hw : InInfinitesimalClass w)
    (hrep : Represents (3 - t) w ρ) :
    ∃ (r v : R3 → ℝ) (X : DensityMatrix ℝ (3-t)) (T : ℝ)
      (d : ℕ → Fin 3 → R3 → ℝ) (F : Finset ℕ) (ε : ℕ → ℝ),
      r =ᵐ[volume] ρ ∧ PositiveRegularDensity (3-t) r ∧
      SolvesLocalPotentialEquations r v X T d F ε ∧ HasClosedInverse r X T v ∧
      HasRegularOccupiedOrbitals X ∧ InInfinitesimalClass v ∧ v ∘ g.reflect =ᵐ[volume] v ∧
      ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C := by
  have hCharge : totalCharge g.molecule = 3 := by
    change (∑ _i : Fin 3, (1 : ℝ)) = 3
    norm_num
  have hN : 0 < 3 - t := by linarith
  have hZ : 3 - t ≤ totalCharge g.molecule := by rw [hCharge]; linarith
  obtain ⟨r, v, X, T, d, F, ε, hae, hr, hEq, hinv, hOrbitals, hvUpper⟩ :=
    exists_real_zeroGauge_physical_inverse hN hZ ground density
  have hEven : r ∘ g.reflect =ᵐ[volume] r := by
    have href : r ∘ g.reflect =ᵐ[volume] ρ ∘ g.reflect :=
      g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae hae
    exact href.trans (heven.trans hae.symm)
  have hUnique (a : R3 → ℝ) (ha : InClosableClass ℂ a) (Y : DensityMatrix ℂ (3-t))
      (hYr : Y.HasDensity r) (hY : Y.IsGround a) : ∃ c : ℝ, a =ᵐ[volume] fun x => v x + c := by
    obtain ⟨_, hX⟩ := commonFormComparison hr.continuous ha hinv.least hYr hY
    exact commonGroundUniqueness hinv hOrbitals ha hX
  obtain ⟨Y, hY, hYr, _⟩ := hinv.complex_witness
  have hvEven := g.inverse_even_of_ae_density hinv.closable_complex hY hYr hEven hUnique
  obtain ⟨Z, hZg, hZρ⟩ := hrep
  have hZr : Z.HasDensity r := by
    filter_upwards [hZρ, hae] with x hsum hx
    simpa only [hx] using hsum
  obtain ⟨c, hc⟩ := hUnique w hw.inClosableClass_complex Z hZr hZg
  have hshift : v =ᵐ[volume] fun x => w x + -c := hc.mono fun x hx => by
    change w x = v x + c at hx
    change v x = w x + -c
    linarith
  exact ⟨r, v, X, T, d, F, ε, hae, hr, hEq, hinv, hOrbitals,
    inInfinitesimalClass_of_ae_add_const hw hshift, hvEven, hvUpper⟩

end EquilateralTrimer

end MolecularGround.Fractional
