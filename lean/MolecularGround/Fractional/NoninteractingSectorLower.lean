module

public import MolecularGround.Fractional.FractionalShiftedTrace
public import MolecularGround.Fractional.SectorReducedProbe

/-!
# The lower bound on the noninteracting sector core
-/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ}

/-- The energy density for one spatial coordinate of a configuration. -/
def sectorSlotDensity (v : R3 → ℝ) (s : ℝ) (f : Config (n + 1) → ℂ)
    (j : Fin (n + 1)) (x : Config (n + 1)) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ‖partialDeriv (j, a) f x‖ ^ 2 +
    (v (pos x j) + s) * ‖f x‖ ^ 2

theorem integral_sectorSlotDensity_eq_slices {v : R3 → ℝ} {s : ℝ}
    {f : Config (n + 1) → ℂ} (j : Fin (n + 1))
    (h : Integrable (sectorSlotDensity v s f j)) :
    (∫ x, sectorSlotDensity v s f j x) =
      ∫ z, ∫ y, sectorSlotDensity v s f j (sectorSlotJoin j (y, z)) := by
  have hm := measurePreserving_sectorSlotJoin j
  rw [← hm.integral_comp (sectorSlotJoin_embedding j)]
  exact integral_prod_symm _ (hm.integrable_comp_of_integrable h)

/-- The lifted potential is integrable against the squared modulus of a
compact configuration test, even for a merely locally integrable potential. -/
theorem integrable_sectorSlotPotential {v : R3 → ℝ} (hv : LocallyIntegrable v volume)
    {f : Config (n + 1) → ℂ} (hf : IsTest f) (j : Fin (n + 1)) :
    Integrable (fun x => v (pos x j) * ‖f x‖ ^ 2) := by
  let K := (fun x => pos x j) '' tsupport f
  let P := (oneLeaves j).staying '' tsupport f
  have hK : IsCompact K := hf.compact.isCompact.image (continuous_pos j)
  have hP : IsCompact P := hf.compact.isCompact.image (oneLeaves j).continuous_staying
  have hvK := (hv.integrableOn_isCompact hK).integrable_indicator hK.measurableSet
  have hP1 : Integrable (P.indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const hP.measure_lt_top.ne).integrable_indicator hP.measurableSet
  have hm := measurePreserving_sectorSlotJoin j
  rw [← hm.integrable_comp_emb (sectorSlotJoin_embedding j)]
  obtain ⟨C, hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  have hnorm : AEStronglyMeasurable
      (fun p : R3 × Config n => ‖f (sectorSlotJoin j p)‖ ^ 2) (volume.prod volume) :=
    ((hf.smooth.continuous.norm.pow 2).measurable.comp hm.measurable).aestronglyMeasurable
  refine ((hvK.mul_prod hP1).bdd_mul hnorm (c := C ^ 2) (ae_of_all _ fun p => ?_)).congr ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2
  · refine ae_of_all _ fun p => ?_
    change ‖f (sectorSlotJoin j p)‖ ^ 2 * (K.indicator v p.1 *
      (P.indicator (fun _ => (1 : ℝ)) p.2)) =
      v (pos (sectorSlotJoin j p) j) * ‖f (sectorSlotJoin j p)‖ ^ 2
    by_cases hp : sectorSlotJoin j p ∈ tsupport f
    · have h1 : p.1 ∈ K := ⟨_, hp, pos_sectorSlotJoin j p⟩
      have h2 : p.2 ∈ P := ⟨_, hp, (oneLeaves j).staying_join _ _⟩
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hp]

theorem sectorSlotDensity_slice_ae {v : R3 → ℝ} {s : ℝ}
    {f : Config (n + 1) → ℂ} (hf : IsTest f) (j : Fin (n + 1))
    (hpot : Integrable (fun x => (v (pos x j) + s) * ‖f x‖ ^ 2)) :
    (fun z => ∫ y, sectorSlotDensity v s f j (sectorSlotJoin j (y, z))) =ᵐ[volume]
      fun z => potentialForm v (fun y => f (sectorSlotJoin j (y, z))) +
        s * ∫ y, ‖f (sectorSlotJoin j (y, z))‖ ^ 2 := by
  have hp := (measurePreserving_sectorSlotJoin j).integrable_comp_of_integrable hpot
  filter_upwards [hp.prod_left_ae] with z hz
  let g := fun y => f (sectorSlotJoin j (y, z))
  have hg := isTest_sectorSlotSlice hf j z
  have hg2 : Integrable (fun y => ‖g y‖ ^ 2) := hg.memLp.integrable_norm_pow two_ne_zero
  have hk : Integrable (fun y => ∑ a, ‖partialDeriv a g y‖ ^ 2) :=
    integrable_finsetSum _ fun a _ => (hg.partialDeriv a).memLp.integrable_norm_pow two_ne_zero
  have hzs : Integrable (fun y => (v y + s) * ‖g y‖ ^ 2) := by
    simpa only [Function.comp_apply, pos_sectorSlotJoin, g] using hz
  have hvg : Integrable (fun y => v y * ‖g y‖ ^ 2) :=
    (hzs.sub (hg2.const_mul s)).congr (ae_of_all _ fun y => by dsimp; ring)
  have hfun : (fun y => sectorSlotDensity v s f j (sectorSlotJoin j (y, z))) =
      fun y => (1 / 2 : ℝ) * (∑ a, ‖partialDeriv a g y‖ ^ 2) +
        (v y * ‖g y‖ ^ 2 + s * ‖g y‖ ^ 2) := by
    funext y
    simp only [sectorSlotDensity, pos_sectorSlotJoin, g,
      partialDeriv_sectorSlotSlice hf.smooth]
    ring
  rw [hfun]
  change (∫ y, ((fun t => (1 / 2 : ℝ) * ∑ a, ‖partialDeriv a g t‖ ^ 2) +
    ((fun t => v t * ‖g t‖ ^ 2) + fun t => s * ‖g t‖ ^ 2)) y) =
      potentialForm v g + s * ∫ y, ‖g y‖ ^ 2
  rw [integral_add' (hk.const_mul (1 / 2 : ℝ)) (hvg.add (hg2.const_mul s)),
    integral_const_mul, integral_add' hvg (hg2.const_mul s), integral_const_mul,
    ← add_assoc]
  rfl

theorem integral_sectorSlotDensity_eq_shiftedForms {v : R3 → ℝ} {s : ℝ}
    {f : Config (n + 1) → ℂ} (hf : IsTest f)
    (j : Fin (n + 1))
    (hpot : Integrable (fun x => (v (pos x j) + s) * ‖f x‖ ^ 2)) :
    (∫ x, sectorSlotDensity v s f j x) =
      ∫ z, potentialForm v (fun y => f (sectorSlotJoin j (y, z))) +
        s * ∫ y, ‖f (sectorSlotJoin j (y, z))‖ ^ 2 := by
  have hkin : Integrable (fun x => (1 / 2 : ℝ) * ∑ a, ‖partialDeriv (j, a) f x‖ ^ 2) :=
    (integrable_finsetSum _ fun a _ =>
      (hf.partialDeriv (j, a)).memLp.integrable_norm_pow two_ne_zero).const_mul _
  have hint : Integrable (sectorSlotDensity v s f j) := hkin.add hpot
  rw [integral_sectorSlotDensity_eq_slices j hint]
  apply integral_congr_ae
  exact sectorSlotDensity_slice_ae hf j hpot

/-- The sector core form is the integral of the one-body core forms on
the fixed-spectator slices, summed over spin and coordinates. -/
theorem noninteractingSectorCore_eq_sliceForms {v : R3 → ℝ} {s : ℝ}
    (hv : LocallyIntegrable v volume)
    {ψ : Spins (n + 1) → Config (n + 1) → ℂ} (hψ : IsSectorTest ψ) :
    noninteractingSectorCore v s ψ =
      ∑ σ, ∑ j : Fin (n + 1), ∫ z : Config n,
        potentialForm v (fun y => ψ σ (sectorSlotJoin j (y, z))) +
        s * ∫ y, ‖ψ σ (sectorSlotJoin j (y, z))‖ ^ 2 := by
    unfold noninteractingSectorCore
    refine Finset.sum_congr rfl fun σ _ => ?_
    let f := ψ σ
    have hf : IsTest f := hψ.1 σ
    have hp (j : Fin (n + 1)) :
        Integrable (fun x => (v (pos x j) + s) * ‖f x‖ ^ 2) :=
      integrable_sectorSlotPotential (hv.add (locallyIntegrable_const s)) hf j
    have hg (j : Fin (n + 1)) :
        Integrable (fun x => ∑ a, ‖partialDeriv (j, a) f x‖ ^ 2) :=
      integrable_finsetSum _ fun a _ =>
        (hf.partialDeriv (j, a)).memLp.integrable_norm_pow two_ne_zero
    calc
      _ = (1 / 2 : ℝ) * (∑ j, ∫ x, ∑ a, ‖partialDeriv (j, a) f x‖ ^ 2) +
            ∑ j, ∫ x, (v (pos x j) + s) * ‖f x‖ ^ 2 := by
        congr 1
        · simp_rw [Fintype.sum_prod_type]
          rw [integral_finsetSum _ (fun j _ => hg j)]
        · simp_rw [Finset.sum_mul]
          rw [integral_finsetSum _ (fun j _ => hp j)]
      _ = ∑ j, ∫ x, sectorSlotDensity v s f j x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold sectorSlotDensity
        rw [show (fun x => (1 / 2 : ℝ) * ∑ a, ‖partialDeriv (j, a) f x‖ ^ 2 +
            (v (pos x j) + s) * ‖f x‖ ^ 2) =
            (fun x => (1 / 2 : ℝ) * ∑ a, ‖partialDeriv (j, a) f x‖ ^ 2) +
              (fun x => (v (pos x j) + s) * ‖f x‖ ^ 2) from rfl,
          integral_add' ((hg j).const_mul _) (hp j), integral_const_mul]

      _ = _ := Finset.sum_congr rfl fun j _ => integral_sectorSlotDensity_eq_shiftedForms hf j (hp j)

/-- A valid one-body shift makes every smooth antisymmetric sector form
nonnegative. -/
theorem noninteractingSectorCore_nonneg {v : R3 → ℝ} {s : ℝ}
    (hv : LocallyIntegrable v volume) (hs : ValidFormShift ℂ v s)
    {m : ℕ} {ψ : Spins m → Config m → ℂ} (hψ : IsSectorTest ψ) :
    0 ≤ noninteractingSectorCore v s ψ := by
  cases m with
  | zero => simp
  | succ n =>
    rw [noninteractingSectorCore_eq_sliceForms hv hψ]
    refine Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun j _ => integral_nonneg fun z => ?_
    exact hs _ (isTest_sectorSlotSlice (hψ.1 σ) j z)

theorem HasClosedNoninteractingSectorValue.nonneg_of_validShift
    {n : ℕ} {v : R3 → ℝ} {s E : ℝ} {ψ : Spins n → Config n → ℂ}
    (hE : HasClosedNoninteractingSectorValue v s ψ E)
    (hv : LocallyIntegrable v volume) (hs : ValidFormShift ℂ v s) : 0 ≤ E := by
  obtain ⟨u, hu, -, -, hlim⟩ := hE
  exact ge_of_tendsto' hlim fun k => noninteractingSectorCore_nonneg hv hs (hu k)

end MolecularGround.Fractional
