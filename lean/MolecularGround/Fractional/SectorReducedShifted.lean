module

public import MolecularGround.Fractional.SectorReducedMatching
public import MolecularGround.Fractional.SlaterStationary

/-!
# The shifted trace from spatial rank-one probes

An expansion of the one-body form gives a corresponding expansion of
the sum of its spatial slices. For a natural matrix, this sums to the
same extended trace. A representation for finite sector values alone
suffices for the lower bound on the ensemble.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

def shiftedOrbitalValue (v : R3 → ℝ) (s : ℝ) (f : R3 → ℂ) : ℝ≥0∞ :=
  ⨅ e : {e : ℝ // HasClosedFormValue v f e},
    ENNReal.ofReal (e.1 + s * ∫ x, ‖f x‖ ^ 2)

structure FormProbeExpansion (v : R3 → ℝ) (s : ℝ) where
  ι : Type
  countable : Countable ι
  probe : ι → R3 → ℂ
  memLp : ∀ i, MemLp (probe i) 2 volume
  eval : ∀ f : R3 → ℂ, MemLp f 2 volume →
    shiftedOrbitalValue v s f =
      ∑' i, ENNReal.ofReal (‖∫ y, inner ℂ (probe i y) (f y)‖ ^ 2)

def sectorSliceTrace (v : R3 → ℝ) (s : ℝ) {n : ℕ} (ψ : Spins (n+1) → Config (n+1) → ℂ) :
    ℝ≥0∞ :=
  ∑ j, ∑ σ, ∫⁻ z, shiftedOrbitalValue v s (fun y => ψ σ (sectorSlotJoin j (y,z)))

variable {Γ : FockEnsemble} {N s E : ℝ} {v : R3 → ℝ} {Y : DensityMatrix ℂ N} {n : ℕ}

namespace FormProbeExpansion

variable (P : FormProbeExpansion v s)

theorem matrix_trace (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N) :
    Y.shiftedEnergy v s = ∑' i, Γ.rankOneExpectation (P.probe i) := by
  simp_rw [fun i => h.rankOneExpectation hΓ (P.memLp i)]
  rw [tsum_comm]
  refine tsum_congr fun l => ?_
  rw [ENNReal.tsum_mul_left]
  by_cases hl : Y.occupation l = 0
  · simp [hl]
  exact congrArg (ENNReal.ofReal (Y.occupation l) * ·) (P.eval _ (Y.memLp l hl))

theorem slot_trace {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    (∑' i, ENNReal.ofReal (∫ z, ‖sliceOverlap (P.probe i) j f z‖ ^ 2)) =
      ∫⁻ z, shiftedOrbitalValue v s (fun y => f (sectorSlotJoin j (y,z))) := by
  have : Countable P.ι := P.countable
  have hi (i) := (memLp_sliceOverlap (P.memLp i) hf j).integrable_norm_pow two_ne_zero
  simp_rw [fun i => ofReal_integral_eq_lintegral_ofReal (hi i)
    (ae_of_all _ fun _ => sq_nonneg _)]
  rw [← lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_memLp_slice hf j] with z hz
  exact (P.eval _ hz).symm

theorem sector_trace {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    (∑' i, ENNReal.ofReal (sectorProbe (P.probe i) ψ).re) = sectorSliceTrace v s ψ := by
  have hp (i : P.ι) (j : Fin (n+1)) (σ : Spins (n+1)) :
      0 ≤ ∫ z, ‖sliceOverlap (P.probe i) j (ψ σ) z‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  simp_rw [fun i => sectorProbe_eq_sliceOverlap (P.memLp i) hψ, Complex.ofReal_re,
    fun i => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun j _ => Finset.sum_nonneg (s := Finset.univ) fun σ _ => hp i j σ),
    fun i j => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun σ _ => hp i j σ)]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_congr rfl fun σ _ => P.slot_trace (hψ σ) j

end FormProbeExpansion

lemma shiftedOrbitalValue_eq {f : R3 → ℂ} (hv : InClosableClass ℂ v) (hf : MemLp f 2 volume)
    (hE : HasClosedFormValue v f E) :
    shiftedOrbitalValue v s f = ENNReal.ofReal (E + s * ∫ x, ‖f x‖ ^ 2) := by
  unfold shiftedOrbitalValue
  refine le_antisymm (iInf_le_of_le ⟨E,hE⟩ le_rfl) (le_iInf fun e => ?_)
  rw [closedFormValue_unique_complex hv hf hE e.2]

private lemma slot_integral {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume)
    (j : Fin (n+1)) (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    {q : Config n → ℝ} (hq : Integrable q)
    (he : ∀ᵐ z, HasClosedFormValue v (fun y => f (sectorSlotJoin j (y,z))) (q z)) :
    0 ≤ (∫ z, q z) + s * ∫ x, ‖f x‖ ^ 2 ∧
    (∫⁻ z, shiftedOrbitalValue v s (fun y => f (sectorSlotJoin j (y,z)))) =
      ENNReal.ofReal ((∫ z, q z) + s * ∫ x, ‖f x‖ ^ 2) := by
  have h : Integrable (fun p => ‖f (sectorSlotJoin j p)‖ ^ 2) (volume.prod volume) :=
    (measurePreserving_sectorSlotJoin j).integrable_comp_of_integrable
      (hf.integrable_norm_pow two_ne_zero)
  let r := fun z => q z + s * ∫ y, ‖f (sectorSlotJoin j (y,z))‖ ^ 2
  have hr : Integrable r := hq.add (h.integral_prod_right.const_mul _)
  have hn : 0 ≤ᵐ[volume] r := by
    filter_upwards [ae_memLp_slice hf j, he] with z hz hze
    exact hs.nonneg_value hz hze
  have hid : (∫ z, r z) = (∫ z, q z) + s * ∫ x, ‖f x‖ ^ 2 := by
    rw [← (measurePreserving_sectorSlotJoin j).integral_comp (sectorSlotJoin_embedding j)
      (fun x => ‖f x‖ ^ 2)]
    unfold r
    erw [integral_prod_symm _ h, integral_add hq (h.integral_prod_right.const_mul s),
      integral_const_mul]
  rw [← hid]
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hr hn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_memLp_slice hf j, he] with z hz hze
  exact shiftedOrbitalValue_eq hv hz hze

theorem SlaterStationary.HasSliceRepresentation.trace_eq
    {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (h : SlaterStationary.HasSliceRepresentation v s ψ E)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    sectorSliceTrace v s ψ = ENNReal.ofReal E := by
  obtain ⟨q,hq,he,rfl⟩ := h
  have hr (j σ) := slot_integral (hψ σ) j hv hs (hq j σ) (he j σ)
  simp_rw [sectorSliceTrace, fun j σ => (hr j σ).2, fun j =>
    (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun σ _ => (hr j σ).1)).symm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun σ _ => (hr j σ).1)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sectorNormSq, mul_assoc, mul_left_comm]

def FockEnsemble.sliceTrace (Γ : FockEnsemble) (v : R3 → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' n, sectorSliceTrace v s ((Γ.vector k).wave (n+1))

theorem FormProbeExpansion.sliceTrace (P : FormProbeExpansion v s)
    (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N) :
    Γ.sliceTrace v s = Y.shiftedEnergy v s := by
  rw [P.matrix_trace h hΓ]
  unfold FockEnsemble.sliceTrace FockEnsemble.rankOneExpectation
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]
  refine congrArg ((Γ.weight k : ℝ≥0∞) * ·) ?_
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  have hz : (∑' i, ENNReal.ofReal (sectorProbe (P.probe i) ((Γ.vector k).wave 0)).re) = 0 :=
    by simp [sectorProbe]
  rw [hz,zero_add]
  exact tsum_congr fun n => (P.sector_trace ((Γ.vector k).memLp (n+1))).symm

namespace FockEnsemble

theorem noninteractingShiftedEnergy_succ (Γ : FockEnsemble) (v : R3 → ℝ) (s : ℝ) :
    Γ.noninteractingShiftedEnergy v s = ∑' k, (Γ.weight k : ℝ≥0∞) *
      ∑' n, noninteractingSectorShiftedEnergy v s ((Γ.vector k).wave (n+1)) := by
  refine tsum_congr fun k => ?_
  rw [tsum_eq_zero_add' CompleteLattice.summable, noninteractingSectorShiftedEnergy_vacuum, zero_add]

/-- Only finite sector values of positively weighted components enter this hypothesis. -/
def HasSliceValues (Γ : FockEnsemble) (v : R3 → ℝ) (s : ℝ) : Prop :=
  ∀ k, Γ.weight k ≠ 0 → ∀ n E,
    HasClosedNoninteractingSectorValue v s ((Γ.vector k).wave (n+1)) E →
    SlaterStationary.HasSliceRepresentation v s ((Γ.vector k).wave (n+1)) E

theorem IsNaturalMatrix.shiftedEnergy_le (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (P : FormProbeExpansion v s) (hS : Γ.HasSliceValues v s) :
    Y.shiftedEnergy v s ≤ Γ.noninteractingShiftedEnergy v s := by
  rw [← P.sliceTrace h hΓ, Γ.noninteractingShiftedEnergy_succ]
  refine tsum_le_tsum fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  refine mul_le_mul_right (tsum_le_tsum fun n => ?_) _
  exact le_iInf fun E =>
    ((hS k hk n E.val E.property).trace_eq hv hs ((Γ.vector k).memLp (n+1))).le

theorem IsNaturalMatrix.shiftedEnergy_eq (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (P : FormProbeExpansion v s) (hS : Γ.HasSliceValues v s)
    (hD : ∀ k, Γ.weight k ≠ 0 → ∀ n,
      sectorSliceTrace v s ((Γ.vector k).wave (n+1)) ≠ ∞ →
      ∃ E, HasClosedNoninteractingSectorValue v s ((Γ.vector k).wave (n+1)) E) :
    Y.shiftedEnergy v s = Γ.noninteractingShiftedEnergy v s := by
  refine le_antisymm (h.shiftedEnergy_le hΓ hv hs P hS) ?_
  rw [← P.sliceTrace h hΓ, Γ.noninteractingShiftedEnergy_succ]
  refine tsum_le_tsum fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  refine mul_le_mul_right (tsum_le_tsum fun n => ?_) _
  by_cases hn : sectorSliceTrace v s ((Γ.vector k).wave (n+1)) = ∞
  · rw [hn]; exact le_top
  obtain ⟨E,hE⟩ := hD k hk n hn
  rw [(hS k hk n E hE).trace_eq hv hs ((Γ.vector k).memLp (n+1))]
  exact hE.shiftedEnergy_le

/-- At finite Fock energy no hypothesis on recovery from arbitrary slices is needed. -/
theorem IsNaturalMatrix.shiftedEnergy_eq_of_finite (h : Γ.IsNaturalMatrix Y)
    (hΓ : Γ.HasMean N) (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (P : FormProbeExpansion v s) (hS : Γ.HasSliceValues v s)
    (hf : Γ.noninteractingShiftedEnergy v s ≠ ∞) :
    Y.shiftedEnergy v s = Γ.noninteractingShiftedEnergy v s := by
  refine h.shiftedEnergy_eq hΓ hv hs P hS fun k hk n _ => ?_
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
