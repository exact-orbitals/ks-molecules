module

public import MolecularGround.Fractional.SectorClosureShift

/-!
# Recovering one-body slice values from a finite sector trace

The countable probes make the extended shifted value measurable. Finiteness
then gives an actual closed value almost everywhere on the spectator space.
Subtracting the shifted squared norm produces an integrable unshifted energy.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ} {v : R3 → ℝ} {s E : ℝ} {ψ : Spins (n+1) → Config (n+1) → ℂ}

theorem FormProbeExpansion.slot_measurable (P : FormProbeExpansion v s)
    {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    AEMeasurable (fun z => shiftedOrbitalValue v s
      (fun y => f (sectorSlotJoin j (y,z)))) volume := by
  have : Countable P.ι := P.countable
  have hi (i) := (memLp_sliceOverlap (P.memLp i) hf j).integrable_norm_pow two_ne_zero
  have hm : AEMeasurable (fun z => ∑' i, ENNReal.ofReal (‖sliceOverlap (P.probe i) j f z‖ ^ 2)) volume :=
    AEMeasurable.tsum (fun i => (hi i).aemeasurable.ennreal_ofReal)
  refine hm.congr ?_
  filter_upwards [ae_memLp_slice hf j] with z hz
  exact (P.eval _ hz).symm

theorem slot_shifted_measurable (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    AEMeasurable (fun z => shiftedOrbitalValue v s
      (fun y => f (sectorSlotJoin j (y,z)))) volume := by
  obtain ⟨P⟩ := FormProbeExpansion.exists_of_valid hv hs
  have hi : Integrable (fun p => ‖f (sectorSlotJoin j p)‖ ^ 2) (volume.prod volume) :=
    (measurePreserving_sectorSlotJoin j).integrable_comp_of_integrable
      (hf.integrable_norm_pow two_ne_zero)
  refine ((P.slot_measurable hf j).sub hi.integral_prod_right.aemeasurable.ennreal_ofReal).congr ?_
  filter_upwards [ae_memLp_slice hf j] with z hz
  simp only [Pi.sub_apply, shiftedOrbitalValue_add_one hv hs hz]
  exact ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top

theorem finite_slot_values (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume) (j : Fin (n+1))
    (ht : (∫⁻ z, shiftedOrbitalValue v s (fun y => f (sectorSlotJoin j (y,z)))) ≠ ∞) :
    ∃ q : Config n → ℝ, Integrable q ∧
      (∀ᵐ z, HasClosedFormValue v (fun y => f (sectorSlotJoin j (y,z))) (q z)) ∧
      (∫⁻ z, shiftedOrbitalValue v s (fun y => f (sectorSlotJoin j (y,z)))).toReal =
        (∫ z, q z) + s * ∫ x, ‖f x‖ ^ 2 := by
  let F (z : Config n) := shiftedOrbitalValue v s (fun y => f (sectorSlotJoin j (y,z)))
  have hm := slot_shifted_measurable hv hs hf j
  have ha := ae_lt_top' hm ht
  have hi : Integrable (fun p => ‖f (sectorSlotJoin j p)‖ ^ 2) (volume.prod volume) :=
    (measurePreserving_sectorSlotJoin j).integrable_comp_of_integrable
      (hf.integrable_norm_pow two_ne_zero)
  have hr := integrable_toReal_of_lintegral_ne_top hm ht
  have hn := hi.integral_prod_right.const_mul s
  refine ⟨fun z => (F z).toReal - s * ∫ y, ‖f (sectorSlotJoin j (y,z))‖ ^ 2, hr.sub hn, ?_, ?_⟩
  · filter_upwards [ae_memLp_slice hf j, ha] with z hz hfin
    obtain ⟨E,hE⟩ : ∃ E, HasClosedFormValue v (fun y => f (sectorSlotJoin j (y,z))) E := by
      by_contra! h
      have : IsEmpty {E : ℝ // HasClosedFormValue v (fun y => f (sectorSlotJoin j (y,z))) E} :=
        ⟨fun e => h _ e.property⟩
      exact hfin.ne (by simp [shiftedOrbitalValue, iInf_of_isEmpty])
    unfold F
    rw [shiftedOrbitalValue_eq hv hz hE, ENNReal.toReal_ofReal (hs.nonneg_value hz hE),
      add_sub_cancel_right]
    exact hE
  · rw [← (measurePreserving_sectorSlotJoin j).integral_comp (sectorSlotJoin_embedding j)
      (fun x => ‖f x‖ ^ 2)]
    unfold F
    erw [integral_prod_symm _ hi, integral_sub hr hn, integral_const_mul,
      sub_add_cancel, integral_toReal hm ha]

theorem hasSliceRepresentation_of_finite (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (ht : sectorSliceTrace v s ψ ≠ ∞) :
    SlaterStationary.HasSliceRepresentation v s ψ (sectorSliceTrace v s ψ).toReal := by
  unfold sectorSliceTrace at ht ⊢
  have h1 := ENNReal.sum_ne_top.mp ht
  have h2 := fun j => ENNReal.sum_ne_top.mp (h1 j (Finset.mem_univ j))
  choose q hq he hval using fun j σ =>
    finite_slot_values hv hs (hψ σ) j (h2 j σ (Finset.mem_univ σ))
  refine ⟨q,hq,he,?_⟩
  rw [ENNReal.toReal_sum h1]
  simp_rw [fun j => ENNReal.toReal_sum (h2 j), hval]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sectorNormSq, mul_assoc, mul_left_comm]

theorem HasClosedNoninteractingSectorValue.sliceRepresentation
    (h : HasClosedNoninteractingSectorValue v s ψ E)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (laws : SectorRecovery.ClosureLaws v s) :
    SlaterStationary.HasSliceRepresentation v s ψ E := by
  have ht := laws.trace hψ h
  have hr := hasSliceRepresentation_of_finite hv hs hψ (ht.symm ▸ ENNReal.ofReal_ne_top)
  rwa [ht, ENNReal.toReal_ofReal (h.nonneg_of_validShift hv.locallyIntegrable hs)] at hr

theorem SlaterStationary.IsStationary.closed_test_of_closure
    {t : Spins (n+1) → Config (n+1) → ℂ} {a : ℝ}
    (h : SlaterStationary.IsStationary v ψ E) (hv : InClosableClass ℂ v)
    (hs : ValidFormShift ℂ v s) (hm : ∀ σ, MemLp (ψ σ) 2 volume)
    (hψ : HasClosedNoninteractingSectorValue v s ψ a) (ht : IsSectorTest t)
    (laws : SectorRecovery.ClosureLaws v s) :
    ∃ P M, HasClosedNoninteractingSectorValue v s (ψ + t) P ∧
      HasClosedNoninteractingSectorValue v s (ψ - t) M ∧
      P - M = 4 * (E + (n+1 : ℕ) * s) * ∑ σ, ∫ x, (inner ℂ (ψ σ x) (t σ x)).re := by
  refine h.closed_test ((inClosableClass_complex_iff_real v).mp hv) hm ht fun u hu => ?_
  have hmu (σ) : MemLp ((ψ + u) σ) 2 volume := (hm σ).add (hu.1 σ).memLp
  have hc : HasClosedNoninteractingSectorValue v s u (noninteractingSectorCore v s u) := by
    refine ⟨fun _ => u, fun _ => hu, ?_, fun _ => ?_, ?_⟩
    · simp [noninteractingSectorCore, partialDeriv]
    · simp
    · simp
  obtain ⟨b,hb⟩ := laws.span hmu (Submodule.add_mem _
    (Submodule.subset_span ⟨hm,_,hψ⟩) (Submodule.subset_span ⟨fun σ => (hu.1 σ).memLp,_,hc⟩))
  exact ⟨b,hb,hb.sliceRepresentation hv hs hmu laws⟩

end MolecularGround.Fractional
