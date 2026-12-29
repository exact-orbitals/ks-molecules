module

public import MolecularGround.Fractional.SectorClosedLinear
public import MolecularGround.Fractional.SectorClosureShift
public import MolecularGround.Fractional.SectorCoreSliceTrace

/-! The actual one-body probes give sector closure at every valid shift. -/

open MeasureTheory
open scoped ENNReal

public section

namespace MolecularGround.Fractional

variable {v : R3 → ℝ} {s : ℝ}

private theorem shift_add_one_valid (hs : ValidFormShift ℂ v s) :
    ValidFormShift ℂ v (s + 1) := by
  intro f hf
  have hm : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith [hs f hf]

/-- The Parseval probes of the one-body form completion satisfy the actual
sector closure laws at the shift that controls the physical norm. -/
theorem SectorRecovery.ClosureLaws.actual_add_one (hv : InClosableClass ℂ v)
    (hs : ValidFormShift ℂ v s) : SectorRecovery.ClosureLaws v (s + 1) := by
  obtain ⟨P⟩ := FormProbeExpansion.exists_of_valid hv hs
  refine SectorRecovery.ClosureLaws.of_probes
    (fun n i => P.sectorCoefficient (n := n) i) ?_ ?_
  · intro n f hf
    exact P.sectorCoefficient_hasSum_core hv (shift_add_one_valid hs) hf
  · intro n f hf
    exact P.sectorCoefficient_mass hf

/-- The sector closure laws hold at any valid shift for the complex
closable one-body form. -/
theorem SectorRecovery.ClosureLaws.actual (hv : InClosableClass ℂ v)
    (hs : ValidFormShift ℂ v s) : SectorRecovery.ClosureLaws v s :=
  (SectorRecovery.ClosureLaws.actual_add_one hv hs).of_add_one hv hs

/-- Every count sector has unique finite closed values at a valid shift.
The vacuum has the constant value zero. -/
theorem HasClosedNoninteractingSectorValue.unique_actual (hv : InClosableClass ℂ v)
    (hs : ValidFormShift ℂ v s) {n : ℕ} {ψ : Spins n → Config n → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) {a b : ℝ}
    (ha : HasClosedNoninteractingSectorValue v s ψ a)
    (hb : HasClosedNoninteractingSectorValue v s ψ b) : a = b := by
  cases n with
  | zero =>
      exact (hasClosedNoninteractingSectorValue_vacuum ha).trans
        (hasClosedNoninteractingSectorValue_vacuum hb).symm
  | succ n =>
      have laws := SectorRecovery.ClosureLaws.actual hv hs
      exact (ENNReal.ofReal_eq_ofReal_iff (ha.nonneg_of_validShift hv.locallyIntegrable hs)
        (hb.nonneg_of_validShift hv.locallyIntegrable hs)).1
        ((laws.trace hψ ha).symm.trans (laws.trace hψ hb))

/-- The uniqueness predicate used by the stationary Slater realization. -/
theorem noninteractingSectorValue_unique_actual (hv : InClosableClass ℂ v)
    (hs : ValidFormShift ℂ v s) : UniqueSectorValues v s := by
  intro n ψ hψ _ _ a b ha hb
  exact HasClosedNoninteractingSectorValue.unique_actual hv hs hψ ha hb

/-- The normal Fock trace and the natural one-body trace agree at every
valid shift, including infinite traces. -/
theorem FockEnsemble.IsNaturalMatrix.shiftedEnergy_eq_actual {N : ℝ}
    {Γ : FockEnsemble} {Y : DensityMatrix ℂ N} (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) :
    Y.shiftedEnergy v s = Γ.noninteractingShiftedEnergy v s :=
  SectorRecovery.shiftedEnergy_eq h hΓ hv hs (SectorRecovery.ClosureLaws.actual hv hs)

/-- Finite shifted trace supplies closed form values for every count of
each ensemble entry of positive weight, including the vacuum. -/
theorem FockEnsemble.exists_closedSectorValue_of_finiteShiftedEnergy
    {N : ℝ} {Γ : FockEnsemble} (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hfinite : Γ.noninteractingShiftedEnergy v s ≠ ⊤)
    (k : ℕ) (hk : Γ.weight k ≠ 0) (n : ℕ) :
    ∃ E, HasClosedNoninteractingSectorValue v s ((Γ.vector k).wave n) E := by
  cases n with
  | zero => exact ⟨0, vacuum_hasClosedNoninteractingSectorValue _ _ _⟩
  | succ n =>
      obtain ⟨Y, hY⟩ := Γ.exists_natural_matrix hΓ
      have hYfinite : Y.shiftedEnergy v s ≠ ⊤ :=
        (hY.shiftedEnergy_eq_actual hΓ hv hs) ▸ hfinite
      obtain ⟨ι, b, e, hi, ho, he, hz⟩ := hY
      exact (show SectorRecovery.Diagonal Γ Y b e from ⟨hi, ho, he, hz⟩).closed
        hΓ hv hs hYfinite (SectorRecovery.ClosureLaws.actual hv hs) k hk n

end MolecularGround.Fractional
