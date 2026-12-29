module

public import MolecularGround.Fractional.SectorFormProbeExpansion

/-!
# Shifted trace comparison at any valid lower bound

The adjoint basis computes the form with one extra unit of shift. This
adds the finite mean particle number to both extended traces, so it
cancels even if either initial trace is infinite.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {Γ : FockEnsemble} {N s : ℝ} {v : R3 → ℝ} {Y : DensityMatrix ℂ N} {n : ℕ}

lemma shiftedOrbitalValue_add_one (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    shiftedOrbitalValue v (s+1) f = shiftedOrbitalValue v s f +
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  by_cases h : ∃ E, HasClosedFormValue v f E
  · obtain ⟨E,hE⟩ := h
    rw [shiftedOrbitalValue_eq hv hf hE, shiftedOrbitalValue_eq hv hf hE,
      ← ENNReal.ofReal_add (hs.nonneg_value hf hE) (integral_nonneg fun _ => sq_nonneg _)]
    congr 1
    ring
  · have : IsEmpty {e : ℝ // HasClosedFormValue v f e} := ⟨fun e => h ⟨e.1,e.2⟩⟩
    simp [shiftedOrbitalValue, iInf_of_isEmpty]

theorem DensityMatrix.shiftedEnergy_add_one (Y : DensityMatrix ℂ N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) :
    Y.shiftedEnergy v (s+1) = Y.shiftedEnergy v s + ENNReal.ofReal N := by
  have ht := ENNReal.ofReal_tsum_of_nonneg Y.occupation_nonneg Y.trace.summable
  rw [Y.trace.tsum_eq] at ht
  rw [ht, shiftedEnergy, shiftedEnergy, ← tsum_add]
  refine tsum_congr fun i => ?_
  change ENNReal.ofReal (Y.occupation i) * shiftedOrbitalValue v (s+1) (Y.orbital i) =
    ENNReal.ofReal (Y.occupation i) * shiftedOrbitalValue v s (Y.orbital i) + _
  by_cases hi : Y.occupation i = 0
  · simp [hi]
  rw [shiftedOrbitalValue_add_one hv hs (Y.memLp i hi), Y.integral_norm_sq_orbital hi,
    ENNReal.ofReal_one, mul_add, mul_one]

private lemma slot_add_one (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    (∫⁻ z, shiftedOrbitalValue v (s+1) (fun y => f (sectorSlotJoin j (y,z)))) =
    (∫⁻ z, shiftedOrbitalValue v s (fun y => f (sectorSlotJoin j (y,z)))) +
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  have hi : Integrable (fun p => ‖f (sectorSlotJoin j p)‖ ^ 2) (volume.prod volume) :=
    (measurePreserving_sectorSlotJoin j).integrable_comp_of_integrable
      (hf.integrable_norm_pow two_ne_zero)
  rw [← (measurePreserving_sectorSlotJoin j).integral_comp (sectorSlotJoin_embedding j)
    (fun x => ‖f x‖ ^ 2)]
  erw [integral_prod_symm _ hi, ofReal_integral_eq_lintegral_ofReal hi.integral_prod_right
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _),
    ← lintegral_add_right' _ hi.integral_prod_right.aemeasurable.ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_memLp_slice hf j] with z hz
  exact shiftedOrbitalValue_add_one hv hs hz

theorem sectorSliceTrace_add_one (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    {ψ : Spins (n+1) → Config (n+1) → ℂ} (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    sectorSliceTrace v (s+1) ψ = sectorSliceTrace v s ψ +
      ((n+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ψ) := by
  simp_rw [sectorSliceTrace, fun σ j => slot_add_one hv hs (hψ σ) j, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sectorNormSq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]

theorem FockEnsemble.sliceTrace_add_one (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) :
    Γ.sliceTrace v (s+1) = Γ.sliceTrace v s + ENNReal.ofReal N := by
  simp_rw [sliceTrace, fun k n => sectorSliceTrace_add_one hv hs ((Γ.vector k).memLp (n+1)),
    tsum_add, mul_add]
  rw [tsum_add]
  congr 1
  rw [← hΓ.2, tsum_eq_zero_add' CompleteLattice.summable (f := fun n : ℕ =>
    (n : ℝ≥0∞) * Γ.blockWeight n), Nat.cast_zero, zero_mul, zero_add]
  unfold blockWeight
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  refine tsum_congr fun k => ?_
  rw [mul_left_comm]

theorem FockEnsemble.IsNaturalMatrix.sliceTrace (h : Γ.IsNaturalMatrix Y)
    (hΓ : Γ.HasMean N) (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) :
    Γ.sliceTrace v s = Y.shiftedEnergy v s := by
  obtain ⟨P⟩ := FormProbeExpansion.exists_of_valid hv hs
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp
    ((Γ.sliceTrace_add_one hΓ hv hs).symm.trans
      ((P.sliceTrace h hΓ).trans (Y.shiftedEnergy_add_one hv hs)))

namespace FockEnsemble

theorem IsNaturalMatrix.shiftedEnergy_le_of_slices (h : Γ.IsNaturalMatrix Y)
    (hΓ : Γ.HasMean N) (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hS : Γ.HasSliceValues v s) :
    Y.shiftedEnergy v s ≤ Γ.noninteractingShiftedEnergy v s := by
  rw [← h.sliceTrace hΓ hv hs, Γ.noninteractingShiftedEnergy_succ]
  refine tsum_le_tsum fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  refine mul_le_mul_right (tsum_le_tsum fun n => ?_) _
  exact le_iInf fun E =>
    ((hS k hk n E.val E.property).trace_eq hv hs ((Γ.vector k).memLp (n+1))).le

theorem IsNaturalMatrix.shiftedEnergy_eq_of_slices (h : Γ.IsNaturalMatrix Y)
    (hΓ : Γ.HasMean N) (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hS : Γ.HasSliceValues v s)
    (hD : ∀ k, Γ.weight k ≠ 0 → ∀ n,
      sectorSliceTrace v s ((Γ.vector k).wave (n+1)) ≠ ∞ →
      ∃ E, HasClosedNoninteractingSectorValue v s ((Γ.vector k).wave (n+1)) E) :
    Y.shiftedEnergy v s = Γ.noninteractingShiftedEnergy v s := by
  refine le_antisymm (h.shiftedEnergy_le_of_slices hΓ hv hs hS) ?_
  rw [← h.sliceTrace hΓ hv hs, Γ.noninteractingShiftedEnergy_succ]
  refine tsum_le_tsum fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  refine mul_le_mul_right (tsum_le_tsum fun n => ?_) _
  by_cases hn : sectorSliceTrace v s ((Γ.vector k).wave (n+1)) = ∞
  · rw [hn]; exact le_top
  obtain ⟨E,hE⟩ := hD k hk n hn
  rw [(hS k hk n E hE).trace_eq hv hs ((Γ.vector k).memLp (n+1))]
  exact hE.shiftedEnergy_le

theorem IsNaturalMatrix.shiftedEnergy_eq_of_finite_slices (h : Γ.IsNaturalMatrix Y)
    (hΓ : Γ.HasMean N) (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hS : Γ.HasSliceValues v s)
    (hf : Γ.noninteractingShiftedEnergy v s ≠ ∞) :
    Y.shiftedEnergy v s = Γ.noninteractingShiftedEnergy v s := by
  refine h.shiftedEnergy_eq_of_slices hΓ hv hs hS fun k hk n _ => ?_
  by_contra! hno
  have : IsEmpty {E : ℝ // HasClosedNoninteractingSectorValue v s
      ((Γ.vector k).wave (n+1)) E} := ⟨fun e => hno e.val e.property⟩
  apply hf
  apply top_unique
  unfold noninteractingShiftedEnergy
  refine le_trans ?_ (le_tsum _ k)
  refine le_trans ?_ (mul_le_mul_right (le_tsum _ (n+1)) _)
  simp [noninteractingSectorShiftedEnergy, iInf_of_isEmpty, ENNReal.mul_top, hk]

end FockEnsemble
end MolecularGround.Fractional
