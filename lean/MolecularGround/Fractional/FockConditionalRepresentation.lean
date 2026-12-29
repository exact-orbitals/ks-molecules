module

public import MolecularGround.Fractional.FockPhysicalGroundDensity
public import MolecularGround.Fractional.FractionalPotentialRegularity
public import MolecularGround.Fractional.Headlines
public import MolecularGround.Fractional.SectorReducedMatching
public import MolecularGround.Fractional.SlaterShiftedEnergy
public import MolecularGround.Fractional.SlaterStationary

/-! The physical real-mean representation with the fixed-sector positivity inputs. -/

open MeasureTheory
open scoped ContDiff ENNReal

public section

namespace MolecularGround.Fractional

/-- At a positive mean up to the total nuclear charge, the four fixed-sector
positivity inputs suffice for the real-mean physical representation theorem. -/
theorem physical_representation_of_providerPositivity {mol : Molecule} {N : ℝ}
    {ρ : R3 → ℝ} {Γ : FockEnsemble} (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) :
    PhysicalRepresentation mol N ρ := by
  obtain ⟨r, hae, hr, hLip, hSmooth, l, hl, hlb⟩ :=
    FockEnsemble.exists_regularPhysicalDensity_representative hN hZ small descent formal none ground density
  refine physical_representation_of_leaves ⟨hN, hZ⟩ ground density
    (fun _ _ _ => ⟨r, hae, hr⟩) ?_
  intro r' X T v g F ε i hae' hr' hequations hinv _ _
  have heq : r' = r :=
    (hr'.continuous.ae_eq_iff_eq volume hr.continuous).1 (hae'.trans hae.symm)
  subst r'
  obtain ⟨v', hv', hinv', horbitals, hreg⟩ :=
    hequations.regular_closedInverse hinv hr hLip hSmooth hl hlb
  exact ⟨v', hv', hinv', horbitals, hreg.bounded, hreg.smooth⟩


/-- A stationary determinant law realizes a normal minimizer if the shifted
closed-form trace of each natural matrix is bounded above by that of its
normal Fock ensemble. The reverse inequality at the trial ensemble is given
by the Slater sector construction. -/
theorem HasStationaryDeterminantMixture.exists_normalMinimizer_of_shiftedTraceLower
    {N : ℝ} {v ρ : R3 → ℝ} {s : ℝ} {Y : DensityMatrix ℂ N}
    (h : HasStationaryDeterminantMixture Y v) (hv : InClosableClass ℂ v)
    (hs : ValidFormShift ℂ v s) (hg : Y.IsGround v) (hρ : Y.HasDensity ρ)
    (forward : ∀ (Δ : FockEnsemble) (Z : DensityMatrix ℂ N),
      Δ.HasMean N → Δ.IsNaturalMatrix Z →
      Z.shiftedEnergy v s ≤ Δ.noninteractingShiftedEnergy v s) :
    ∃ (L : SlaterLaw Y) (ε : ℕ → ℝ) (E : ℝ),
      L.ensemble.HasMean N ∧ L.ensemble.HasDensity ρ ∧ Y.HasEnergy v E ∧
      L.ensemble.noninteractingShiftedEnergy v s = ENNReal.ofReal (E + s * N) ∧
      (∀ Δ : FockEnsemble, Δ.HasMean N →
        L.ensemble.noninteractingShiftedEnergy v s ≤ Δ.noninteractingShiftedEnergy v s) ∧
      ∀ k, L.p k ≠ 0 →
        let ψ := (L.ensemble.vector k).wave (L.S k).card
        sectorNormSq ψ = 1 ∧ SlaterStationary.IsStationary v ψ (∑ b ∈ L.S k, ε b.1) ∧
          HasClosedNoninteractingSectorValue v s ψ (∑ b ∈ L.S k, (ε b.1 + s)) := by
  obtain ⟨L, ε, hmean, hdensity, _, hatom⟩ := h.realize ((inClosableClass_complex_iff_real v).mp hv) s
  obtain ⟨E, hE, hmin⟩ := hg
  have hY := ((hasEnergy_iff_shiftedEnergy_complex Y hv hs).1 hE).2
  have hmatrix (Z : DensityMatrix ℂ N) : Y.shiftedEnergy v s ≤ Z.shiftedEnergy v s := by
    by_cases htop : Z.shiftedEnergy v s = (⊤ : ℝ≥0∞)
    · rw [htop]
      exact le_top
    · have hZ := Z.hasEnergy_of_shiftedEnergy_ne_top hs
        (fun _ hf => closedFormValue_unique_complex hv hf) htop
      have hZeq := ((hasEnergy_iff_shiftedEnergy_complex Z hv hs).1 hZ).2
      rw [hY, hZeq]
      exact ENNReal.ofReal_le_ofReal (add_le_add_left (hmin Z _ hZ) _)
  have hlower (Δ : FockEnsemble) (hΔ : Δ.HasMean N) :
      Y.shiftedEnergy v s ≤ Δ.noninteractingShiftedEnergy v s := by
    obtain ⟨Z, hZ⟩ := Δ.exists_natural_matrix hΔ
    exact (hmatrix Z).trans (forward Δ Z hΔ hZ)
  have heq : L.ensemble.noninteractingShiftedEnergy v s = Y.shiftedEnergy v s :=
    le_antisymm (L.shiftedEnergy_le hv hs) (hlower L.ensemble hmean)
  exact ⟨L, ε, E, hmean, hdensity ρ hρ, hE, heq.trans hY, fun Δ hΔ => heq ▸ hlower Δ hΔ, hatom⟩

end MolecularGround.Fractional
