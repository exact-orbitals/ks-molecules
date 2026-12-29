module

public import MolecularGround.Fractional.FockConditionalRepresentation
public import MolecularGround.Fractional.FockConditionalUniqueness
public import MolecularGround.Fractional.SectorClosureShift

/-!
# Normal Fock representation from sector closure

One fixed stationary Slater law realizes the chosen one-body minimizer
at every admissible shift. The competing ensembles retain their original
waves when the kinetic witness is transferred back from natural orbitals.
-/

open MeasureTheory
open scoped ContDiff ENNReal

public section

namespace MolecularGround.Fractional

variable {N : ℝ} {v ρ : R3 → ℝ} {s : ℝ} {Y : DensityMatrix ℂ N}

theorem normalShiftedTrace_of_closure (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (h : SectorRecovery.ClosureLaws v (s+1)) : NormalShiftedTraceCorrespondence N v s :=
  fun _ _ hΓ hY => SectorRecovery.shiftedEnergy_eq hY hΓ hv hs (h.of_add_one hv hs)

/-- The Slater law is fixed before choosing the shift. -/
theorem SlaterLaw.minimum_of_stationary_ground (L : SlaterLaw Y)
    (h : HasStationaryDeterminantMixture Y v) (hv : InClosableClass ℂ v)
    (hs : ValidFormShift ℂ v s) (hg : Y.IsGround v) (hd : Y.HasDensity ρ)
    (laws : SectorRecovery.ClosureLaws v (s+1)) :
    L.ensemble.noninteractingShiftedEnergy v s = Y.shiftedEnergy v s ∧
    ∀ Δ : FockEnsemble, Δ.HasMean N →
      L.ensemble.noninteractingShiftedEnergy v s ≤ Δ.noninteractingShiftedEnergy v s := by
  obtain ⟨L', _, E, _, _, hE, hval, hmin, _⟩ :=
    h.exists_normalMinimizer_of_shiftedTraceLower hv hs hg hd
      (fun Γ Z hΓ hZ => (normalShiftedTrace_of_closure hv hs laws Γ Z hΓ hZ).le)
  rw [← ((hasEnergy_iff_shiftedEnergy_complex Y hv hs).mp hE).2] at hval
  have heq := le_antisymm (L.shiftedEnergy_le hv hs) (hval.symm.trans_le (hmin _ L.hasMean))
  exact ⟨heq, fun Δ hΔ => (heq.trans hval.symm).trans_le (hmin Δ hΔ)⟩

private theorem original_density {Γ : FockEnsemble} {r : R3 → ℝ}
    (hd : Γ.HasDensity r) (hae : r =ᵐ[volume] ρ) : Γ.HasDensity ρ := by
  refine ⟨hd.1.congr hae, hd.2.1.mp (hae.mono fun x hx hx' => hx ▸ hx'), fun A hA => ?_⟩
  rw [hd.2.2 A hA, integral_congr_ae (ae_restrict_of_ae hae)]

/-- Realize one stationary normal law for all shifts and recover the
kinetic gradient of each competing normal minimizer in its own waves. -/
theorem PhysicalRepresentation.normal_realization_of_closure
    {mol : Molecule} (h : PhysicalRepresentation mol N ρ)
    (laws : ∀ (w : R3 → ℝ) (s : ℝ), InClosableClass ℂ w → ValidFormShift ℂ w s →
      SectorRecovery.ClosureLaws w (s+1)) :
    ∃ (r v : R3 → ℝ) (Y : DensityMatrix ℂ N) (L : SlaterLaw Y) (ε : ℕ → ℝ) (E : ℝ),
      r =ᵐ[volume] ρ ∧ Continuous r ∧ (∀ x, 0 < r x) ∧ InClosableClass ℂ v ∧
      Y.IsGround v ∧ Y.HasDensity r ∧ Y.HasEnergy v E ∧ HasStationaryDeterminantMixture Y v ∧
      IsLocallyBounded (fun x => v x + mol.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ ∧
      L.ensemble.HasMean N ∧ L.ensemble.HasDensity ρ ∧
      (∀ i, Y.occupation i ≠ 0 → IsFormEigenvector v (Y.orbital i) (ε i) ∧
        ε i ≤ 0 ∧ (Y.occupation i < 2 → ε i = 0)) ∧
      (∀ k, L.p k ≠ 0 →
        let ψ := (L.ensemble.vector k).wave (L.S k).card
        sectorNormSq ψ = 1 ∧ SlaterStationary.IsStationary v ψ (∑ b ∈ L.S k, ε b.1) ∧
        ∀ s : ℝ, HasClosedNoninteractingSectorValue v s ψ (∑ b ∈ L.S k, (ε b.1 + s))) ∧
      (∀ s : ℝ, ValidFormShift ℂ v s →
        L.ensemble.noninteractingShiftedEnergy v s = ENNReal.ofReal (E + s * N) ∧
        ∀ Δ : FockEnsemble, Δ.HasMean N →
          L.ensemble.noninteractingShiftedEnergy v s ≤ Δ.noninteractingShiftedEnergy v s) ∧
      (∃ T : ℝ, 0 ≤ T ∧ ∃ G : L.ensemble.Gradient,
        ∑ a, G.directionalMass a = ENNReal.ofReal (2 * T)) ∧
      ∀ (w : R3 → ℝ) (s : ℝ), InClosableClass ℂ w → ValidFormShift ℂ w s →
        ∀ Γ : FockEnsemble, Γ.HasMean N → Γ.HasDensity ρ →
          (∀ Δ : FockEnsemble, Δ.HasMean N →
            Γ.noninteractingShiftedEnergy w s ≤ Δ.noninteractingShiftedEnergy w s) →
          (∃ T : ℝ, 0 ≤ T ∧ ∃ G : Γ.Gradient, ∑ a, G.directionalMass a = ENNReal.ofReal (2 * T)) ∧
          ∃ c : ℝ, w =ᵐ[volume] fun x => v x + c := by
  obtain ⟨r, v, hae, hc, hp, hv, ⟨Y, hg, hd, hm⟩, hb, hsmooth, hu⟩ :=
    h.normal_minimizer_kinetic_and_unique
  obtain ⟨L, ε, hmean, hdens, he, ha⟩ := hm.realize ((inClosableClass_complex_iff_real v).mp hv) 0
  obtain ⟨E, hE, _⟩ := id hg
  have hρ := original_density (hdens _ hd) hae
  have hmin (s : ℝ) (hs : ValidFormShift ℂ v s) :=
    L.minimum_of_stationary_ground hm hv hs hg hd (laws v s hv hs)
  have huniq (w : R3 → ℝ) (s : ℝ) (hw : InClosableClass ℂ w) (hs : ValidFormShift ℂ w s) :=
    hu w s hw hs (normalShiftedTrace_of_closure hw hs (laws w s hw hs))
  obtain ⟨s,hs⟩ := exists_validFormShift hv
  refine ⟨r,v,Y,L,ε,E,hae,hc,hp,hv,hg,hd,hE,hm,hb,hsmooth,hmean,hρ,he,?_,?_,
    (huniq v s hv hs L.ensemble hmean hρ (hmin s hs).2).1,huniq⟩
  · intro k hk
    obtain ⟨hn,hstat,h0⟩ := ha k hk
    refine ⟨hn,hstat,fun t => ?_⟩
    have ht := SectorRecovery.closed_shift hv.locallyIntegrable
      ((L.ensemble.vector k).memLp (L.S k).card) h0 t
    rw [hn, mul_one, sub_zero] at ht
    simpa [Finset.sum_add_distrib] using ht
  · intro t ht
    exact ⟨(hmin t ht).1.trans ((hasEnergy_iff_shiftedEnergy_complex Y hv ht).mp hE).2,
      (hmin t ht).2⟩

end MolecularGround.Fractional
