module

public import MolecularGround.Fractional.SectorReducedKineticConverse
public import MolecularGround.Fractional.SlaterShiftedEnergy
public import MolecularGround.Fractional.InverseStatements
public import MolecularGround.Fractional.FockAttainmentFromContacts
public import MolecularGround.Fractional.SectorCompactCore

/-! Transfer of the matrix uniqueness theorem to the original normal Fock waves. -/

open MeasureTheory
open scoped ContDiff ENNReal

public section

namespace MolecularGround.Fractional

/-- The equality of the extended shifted traces for a normal Fock ensemble
and its natural matrix, including infinite values. -/
@[expose] def NormalShiftedTraceCorrespondence (N : ℝ) (w : R3 → ℝ) (s : ℝ) : Prop :=
  ∀ (Γ : FockEnsemble) (Y : DensityMatrix ℂ N),
    Γ.HasMean N → Γ.IsNaturalMatrix Y →
      Y.shiftedEnergy w s = Γ.noninteractingShiftedEnergy w s

/-- A finite normal minimum transfers to the natural matrix. For this
direction, equality is needed at the minimizer and the Slater upper
inequality suffices for all trials. -/
theorem FockEnsemble.IsNaturalMatrix.isGround_of_finite_normal_minimum
    {N : ℝ} {w : R3 → ℝ} {s : ℝ} {Γ : FockEnsemble} {Y : DensityMatrix ℂ N}
    (hY : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N) (hw : InClosableClass ℂ w)
    (hs : ValidFormShift ℂ w s) (htrace : NormalShiftedTraceCorrespondence N w s)
    (hfin : Γ.noninteractingShiftedEnergy w s ≠ ⊤)
    (hmin : ∀ Δ : FockEnsemble, Δ.HasMean N →
      Γ.noninteractingShiftedEnergy w s ≤ Δ.noninteractingShiftedEnergy w s) :
    Y.IsGround w := by
  have heq := htrace Γ Y hΓ hY
  have hYfin : Y.shiftedEnergy w s ≠ ⊤ := heq ▸ hfin
  have hE := Y.hasEnergy_of_shiftedEnergy_ne_top hs
    (fun _ hf => closedFormValue_unique_complex hw hf) hYfin
  refine ⟨_, hE, fun Z E hZ => ?_⟩
  obtain ⟨L⟩ := SlaterLaw.exists_law Z
  have hl := ((hasEnergy_iff_shiftedEnergy_complex Z hw hs).1 hZ)
  have hle : Y.shiftedEnergy w s ≤ ENNReal.ofReal (E + s * N) :=
    heq.trans_le ((hmin L.ensemble L.hasMean).trans ((L.shiftedEnergy_le hw hs).trans_eq hl.2))
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hl.1] at ht
  linarith

private theorem density_congr {Γ : FockEnsemble} {ρ r : R3 → ℝ}
    (h : Γ.HasDensity ρ) (hae : r =ᵐ[volume] ρ) : Γ.HasDensity r := by
  refine ⟨h.1.congr hae.symm, ?_, fun A hA => ?_⟩
  · filter_upwards [h.2.1, hae] with x hx he
    rwa [he]
  · rw [integral_congr_ae (ae_restrict_of_ae hae)]
    exact h.2.2 A hA


/-- A compact smooth trial at the ceiling (or one particle above it) and the
vacuum give a finite normal trial at every nonnegative real mean. -/
theorem exists_finite_noninteracting_trial (mol : Molecule) (N : ℝ) (hN : 0 ≤ N)
    (w : R3 → ℝ) (s : ℝ) :
    ∃ Γ : FockEnsemble, Γ.HasMean N ∧ Γ.noninteractingShiftedEnergy w s ≠ ⊤ := by
  let q := ⌈N⌉₊ + 1
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.succ_pos ⌈N⌉₊
  have hNq : N ≤ (q : ℝ) :=
    (Nat.le_ceil N).trans (by exact_mod_cast Nat.le_succ ⌈N⌉₊)
  let t := N / q
  have ht : 0 ≤ t := div_nonneg hN hq.le
  have ht₁ : t ≤ 1 := (div_le_one hq).2 hNq
  obtain ⟨vac, hvac⟩ := exists_normalizedSectorState mol 0
  obtain ⟨a, ha⟩ := exists_normalizedSectorState mol q
  obtain ⟨u, hu, huanti, huNorm, _⟩ := State.exists_normalized_smoothCompact_energyApproximants a ha
  let ψ := u 0
  let d (σ : Spins q) (p : Fin q × Fin 3) := partialDeriv p (ψ σ)
  have hg (σ : Spins q) : HasH1Gradient (ψ σ) (d σ) := (hu 0 σ).hasH1Gradient
  let a' : State mol q := ⟨ψ, d, hg, huanti 0, fun σ => (hg σ).integrable_coulomb mol⟩
  have ha' : a'.IsNormalized := huNorm 0
  have hsψ : HasClosedNoninteractingSectorValue w s ψ (noninteractingSectorCore w s ψ) := by
    refine ⟨fun _ => ψ, fun _ => ⟨hu 0, huanti 0⟩, ?_, fun σ => ?_, ?_⟩
    · simp [noninteractingSectorCore, partialDeriv]
    · simp
    · simp
  let Γ := FockEnsemble.twoContact vac a' hvac ha' t ht ht₁
  have hΓ : Γ.HasMean N := by
    have h := FockEnsemble.twoContact_hasMean vac a' hvac ha' t ht ht₁
    have hEq : (1 - t) * (0 : ℕ) + t * (q : ℝ) = N := by
      simp only [Nat.cast_zero, mul_zero, zero_add, t, div_mul_cancel₀ _ hq.ne']
    rwa [hEq] at h
  refine ⟨Γ, hΓ, ?_⟩
  have henergy : Γ.noninteractingShiftedEnergy w s =
      ENNReal.ofReal t * noninteractingSectorShiftedEnergy w s ψ := by
    unfold FockEnsemble.noninteractingShiftedEnergy
    rw [FockEnsemble.twoContact_observable vac a' hvac ha' t ht ht₁
      (fun n φ => noninteractingSectorShiftedEnergy w s φ) (noninteractingSectorShiftedEnergy_zero w s)]
    simp [a']
  rw [henergy]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsψ.shiftedEnergy_le)

/-- Every normal minimum representing the original physical density
has finite kinetic energy in its own waves and the same potential modulo
a constant. The competing potential ranges over the complex closable class. -/
theorem PhysicalRepresentation.normal_minimizer_kinetic_and_unique
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} (h : PhysicalRepresentation mol N ρ) :
    ∃ (r v : R3 → ℝ), r =ᵐ[volume] ρ ∧ Continuous r ∧ (∀ x, 0 < r x) ∧
      InClosableClass ℂ v ∧
      (∃ Y : DensityMatrix ℂ N, Y.IsGround v ∧ Y.HasDensity r ∧
        HasStationaryDeterminantMixture Y v) ∧
      IsLocallyBounded (fun x => v x + mol.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range mol.position)ᶜ ∧
      ∀ (w : R3 → ℝ) (s : ℝ), InClosableClass ℂ w → ValidFormShift ℂ w s →
        NormalShiftedTraceCorrespondence N w s →
        ∀ Γ : FockEnsemble, Γ.HasMean N → Γ.HasDensity ρ →
          (∀ Δ : FockEnsemble, Δ.HasMean N →
            Γ.noninteractingShiftedEnergy w s ≤ Δ.noninteractingShiftedEnergy w s) →
          (∃ T : ℝ, 0 ≤ T ∧ ∃ G : Γ.Gradient, ∑ a, G.directionalMass a = ENNReal.ofReal (2 * T)) ∧
          ∃ c : ℝ, w =ᵐ[volume] fun x => v x + c := by
  obtain ⟨r, v, hae, hc, hp, hv, hY, hbounded, hsmooth, hunique⟩ := h
  refine ⟨r, v, hae, hc, hp, hv, hY, hbounded, hsmooth, ?_⟩
  intro w s hw hs htrace Γ hmean hρ hmin
  obtain ⟨Δ, hΔ, hΔfin⟩ := exists_finite_noninteracting_trial mol N hmean.1 w s
  have hfin := ne_top_of_le_ne_top hΔfin (hmin Δ hΔ)
  obtain ⟨Z, hZ⟩ := Γ.exists_natural_matrix hmean
  have hd := hZ.hasDensity hmean (density_congr hρ hae)
  have hg := hZ.isGround_of_finite_normal_minimum hmean hw hs htrace hfin hmin
  obtain ⟨⟨T, hT⟩, hconst⟩ := hunique w hw Z hd hg
  exact ⟨⟨T, (hZ.hasKineticEnergy_iff hmean).1 hT⟩, hconst⟩

end MolecularGround.Fractional
