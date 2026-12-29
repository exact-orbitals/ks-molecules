module

public import MolecularGround.Fractional.NoninteractingSectorLower
public import MolecularGround.Fractional.SectorReducedShifted
public import MolecularGround.Fractional.SectorWaveProbe

/-!
# Exact slice trace on the smooth compact sector core
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ} {v : R3 → ℝ} {s : ℝ}

private theorem core_shiftedOrbitalValue {f : R3 → ℂ} (hf : IsTest f)
    (hv : InClosableClass ℂ v) :
    shiftedOrbitalValue v s f = ENNReal.ofReal (potentialForm v f + s * ∫ x, ‖f x‖ ^ 2) := by
  apply shiftedOrbitalValue_eq hv hf.memLp
  exact ⟨fun _ => f, ⟨fun _ => hf, by simp [potentialForm, partialDeriv]⟩,
    by simp [TendstoL2], tendsto_const_nhds⟩

private theorem slot_coreSliceTrace {f : Config (n + 1) → ℂ} (hf : IsTest f)
    (j : Fin (n + 1)) (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) :
    (∫⁻ z, shiftedOrbitalValue v s (fun y => f (sectorSlotJoin j (y, z)))) =
    ENNReal.ofReal (∫ z, potentialForm v (fun y => f (sectorSlotJoin j (y, z))) +
      s * ∫ y, ‖f (sectorSlotJoin j (y, z))‖ ^ 2) := by
  let q := fun z => potentialForm v (fun y => f (sectorSlotJoin j (y, z))) +
    s * ∫ y, ‖f (sectorSlotJoin j (y, z))‖ ^ 2
  have hp := integrable_sectorSlotPotential (hv.locallyIntegrable.add (locallyIntegrable_const s)) hf j
  have hk : Integrable (fun x => (1 / 2 : ℝ) * ∑ a, ‖partialDeriv (j, a) f x‖ ^ 2) :=
    (integrable_finsetSum _ fun a _ =>
      (hf.partialDeriv (j, a)).memLp.integrable_norm_pow two_ne_zero).const_mul _
  have hint : Integrable (sectorSlotDensity v s f j) := hk.add hp
  have hq : Integrable q := ((measurePreserving_sectorSlotJoin j).integrable_comp_of_integrable
    hint).integral_prod_right.congr (sectorSlotDensity_slice_ae hf j hp)
  rw [ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ fun z =>
    hs _ (isTest_sectorSlotSlice hf j z))]
  exact lintegral_congr fun z => core_shiftedOrbitalValue (isTest_sectorSlotSlice hf j z) hv

theorem sectorSliceTrace_eq_core {ψ : Spins (n + 1) → Config (n + 1) → ℂ}
    (hψ : IsSectorTest ψ) (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) :
    sectorSliceTrace v s ψ = ENNReal.ofReal (noninteractingSectorCore v s ψ) := by
  rw [noninteractingSectorCore_eq_sliceForms hv.locallyIntegrable hψ, Finset.sum_comm]
  have hn (j : Fin (n + 1)) (σ : Spins (n + 1)) :
      0 ≤ ∫ z, potentialForm v (fun y => ψ σ (sectorSlotJoin j (y, z))) +
        s * ∫ y, ‖ψ σ (sectorSlotJoin j (y, z))‖ ^ 2 :=
    integral_nonneg fun z => hs _ (isTest_sectorSlotSlice (hψ.1 σ) j z)
  simp_rw [sectorSliceTrace, fun j σ => slot_coreSliceTrace (hψ.1 σ) j hv hs,
    ← ENNReal.ofReal_sum_of_nonneg (fun σ _ => hn _ σ)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun σ _ => hn j σ)]

namespace FormProbeExpansion

variable (P : FormProbeExpansion v s)

/-- The coordinate, spin, and one-body probe coefficient of a physical
sector vector. -/
def sectorCoefficient (i : Fin (n + 1) × Spins (n + 1) × P.ι) :
    ProbeSectorL2 (n + 1) →L[ℂ] Lp ℂ 2 (volume : Measure (Config n)) :=
  (waveSliceMap (P.probe i.2.2) (P.memLp i.2.2) i.1).comp (ContinuousLinearMap.proj i.2.1)

theorem sectorCoefficient_mass {ψ : Spins (n + 1) → Config (n + 1) → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    (∑' i, ENNReal.ofReal (‖P.sectorCoefficient i (sectorProbeEmbedding ψ hψ)‖ ^ 2)) =
      sectorSliceTrace v s ψ := by
  let a (j : Fin (n + 1)) (σ : Spins (n + 1)) (i : P.ι) :=
    ENNReal.ofReal (‖P.sectorCoefficient (j, σ, i) (sectorProbeEmbedding ψ hψ)‖ ^ 2)
  change (∑' i : Fin (n + 1) × Spins (n + 1) × P.ι, a i.1 i.2.1 i.2.2) = _
  have hsum : (∑' i : Fin (n + 1) × Spins (n + 1) × P.ι, a i.1 i.2.1 i.2.2) =
      ∑' (j : Fin (n + 1)) (p : Spins (n + 1) × P.ι), a j p.1 p.2 :=
    tsum_prod (f := fun (j : Fin (n + 1)) (p : Spins (n + 1) × P.ι) => a j p.1 p.2)
  rw [hsum, tsum_fintype]
  unfold sectorSliceTrace
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_prod (f := a j), tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← P.slot_trace (hψ σ) j]
  refine tsum_congr fun i => ?_
  change ENNReal.ofReal (‖waveSliceVector (P.probe i) (P.memLp i) j ((hψ σ).toLp _)‖ ^ 2) = _
  rw [norm_sq_waveSliceVector]
  congr 1
  exact integral_congr_ae
    ((sliceOverlap_eq_of_wave_ae (P.probe i) j (hψ σ).coeFn_toLp).mono fun z hz => by simp [hz])

theorem sectorCoefficient_hasSum_core (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    {ψ : Spins (n + 1) → Config (n + 1) → ℂ} (hψ : IsSectorTest ψ) :
    HasSum (fun i => ‖P.sectorCoefficient i (sectorProbeEmbedding ψ
      (fun σ => (hψ.1 σ).memLp))‖ ^ 2) (noninteractingSectorCore v s ψ) := by
  refine hasSum_sq_of_ennreal_mass_eq (noninteractingSectorCore_nonneg hv.locallyIntegrable hs hψ)
    (fun _ => sq_nonneg _) ?_
  rw [P.sectorCoefficient_mass, sectorSliceTrace_eq_core hψ hv hs]

end FormProbeExpansion

end MolecularGround.Fractional
