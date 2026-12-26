module

public import MolecularGround.Analysis.ContinuumLevelProjection

/-! The finite sum of mixed spectral measures cancels on the negative spectrum
as an aggregate. Neither individual pairing nor individual measure is required
to vanish. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

theorem continuum_measure_eq_of_countable_support (μ ν : Measure ℝ) (s : Set ℝ)
    (hs : s.Countable) (hμ : μ sᶜ = 0) (hν : ν sᶜ = 0)
    (hatom : ∀ x ∈ s, μ {x} = ν {x}) : μ = ν := by
  apply Measure.ext
  intro t ht
  have hμ' : μ (t \ s) = 0 := measure_mono_null (fun _ hx => hx.2) hμ
  have hν' : ν (t \ s) = 0 := measure_mono_null (fun _ hx => hx.2) hν
  rw [← measure_inter_add_diff t hs.measurableSet (μ:=μ), hμ', add_zero,
      ← measure_inter_add_diff t hs.measurableSet (μ:=ν), hν', add_zero]
  letI : Countable (↑(t ∩ s)) := (hs.mono inter_subset_right).to_subtype
  have heq : t ∩ s = ⋃ x : ↑(t ∩ s), ({(x:ℝ)} : Set ℝ) := by
    ext x
    simp only [mem_iUnion, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact y.property
  rw [heq]
  have hdisj : Pairwise (Function.onFun Disjoint (fun x : ↑(t ∩ s) => ({(x:ℝ)} : Set ℝ))) := by
    intro x y hxy
    exact disjoint_singleton.mpr (fun h => hxy (Subtype.ext h))
  rw [measure_iUnion hdisj (fun _ => measurableSet_singleton _),
      measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
  exact tsum_congr (fun x => hatom x x.property.2)


theorem continuum_sum_restrict_eq_of_atoms {M : ℕ} (μ ν : Fin M → Measure ℝ)
    (hμfin : ∀ i, IsFiniteMeasure (μ i)) (hνfin : ∀ i, IsFiniteMeasure (ν i))
    (s t : Set ℝ) (hs : s.Countable) (hst : s ⊆ t) (ht : MeasurableSet t)
    (hμ : ∀ i, μ i (t \ s) = 0) (hν : ∀ i, ν i (t \ s) = 0)
    (hatom : ∀ x ∈ s, (∑ i, (μ i).real {x}) = ∑ i, (ν i).real {x}) :
    (∑ i, μ i).restrict t = (∑ i, ν i).restrict t := by
  apply continuum_measure_eq_of_countable_support _ _ s hs
  · rw [Measure.restrict_apply hs.measurableSet.compl, Measure.finsetSum_apply]
    have he : sᶜ ∩ t = t \ s := by ext x; simp [and_comm]
    simp [he,hμ]
  · rw [Measure.restrict_apply hs.measurableSet.compl, Measure.finsetSum_apply]
    have he : sᶜ ∩ t = t \ s := by ext x; simp [and_comm]
    simp [he,hν]
  · intro x hx
    have he : ({x} : Set ℝ) ∩ t = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr (hst hx))
    rw [Measure.restrict_apply (measurableSet_singleton x),
        Measure.restrict_apply (measurableSet_singleton x),he, Measure.finsetSum_apply, Measure.finsetSum_apply]
    have hμtop : ∀ i : Fin M, μ i {x} ≠ ⊤ := fun i => @measure_ne_top _ _ (μ i) (hμfin i) _
    have hνtop : ∀ i : Fin M, ν i {x} ≠ ⊤ := fun i => @measure_ne_top _ _ (ν i) (hνfin i) _
    have h := hatom x hx
    change (∑ i, (μ i {x}).toReal) = ∑ i, (ν i {x}).toReal at h
    rw [← ENNReal.toReal_sum (fun i _ => hμtop i), ← ENNReal.toReal_sum (fun i _ => hνtop i)] at h
    have hh := congrArg ENNReal.ofReal h
    rw [ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr (fun i _ => hμtop i)),
        ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr (fun i _ => hνtop i))] at hh
    exact hh


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The four positive measure groups of the polarization formula have equal
restrictions in opposite pairs on the negative spectrum. -/
theorem continuum_energy_measure_aggregate_cancel (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) {M : ℕ} (g f : Fin M → H) (s : Set ℝ) (hs : s.Countable)
    (hst : s ⊆ Iio 0)
    (hsupp : ∀ u : H, continuumEnergyMeasure B hB c u (Iio 0 \ s) = 0)
    (hzero : ∀ b < 0, continuumPairing g f (continuumAtomProjection B (b+c)⁻¹) = 0) :
    (∑ i, continuumEnergyMeasure B hB c (g i + f i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hB c (g i - f i)).restrict (Iio 0) ∧
    (∑ i, continuumEnergyMeasure B hB c (g i + Complex.I • f i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hB c (g i - Complex.I • f i)).restrict (Iio 0) := by
  have hA (x : ℝ) (hx : x ∈ s) := hzero x (hst hx)
  have hreal (x : ℝ) (hx : x ∈ s) :
      (∑ i, (continuumEnergyMeasure B hB c (g i+f i)).real {x}) =
      ∑ i, (continuumEnergyMeasure B hB c (g i-f i)).real {x} := by
    have h := congrArg Complex.re (hA x hx)
    simp only [continuumPairing, Complex.re_sum, Complex.zero_re] at h
    have hterm (i : Fin M) := congrArg Complex.re
      (continuumEnergyMeasure_cross_atom_eq_projection B hB c x (g i) (f i))
    simp_rw [hterm] at h
    change (∑ i, ((continuumEnergyMeasure B hB c (g i+f i)).real {x} -
        (continuumEnergyMeasure B hB c (g i-f i)).real {x}) / 4) = 0 at h
    rw [← Finset.sum_div, Finset.sum_sub_distrib] at h
    linarith
  have himag (x : ℝ) (hx : x ∈ s) :
      (∑ i, (continuumEnergyMeasure B hB c (g i+Complex.I • f i)).real {x}) =
      ∑ i, (continuumEnergyMeasure B hB c (g i-Complex.I • f i)).real {x} := by
    have h := congrArg Complex.im (hA x hx)
    simp only [continuumPairing, Complex.im_sum, Complex.zero_im] at h
    have hterm (i : Fin M) := congrArg Complex.im
      (continuumEnergyMeasure_cross_atom_eq_projection B hB c x (g i) (f i))
    simp_rw [hterm] at h
    change (∑ i, -((continuumEnergyMeasure B hB c (g i+Complex.I • f i)).real {x} -
        (continuumEnergyMeasure B hB c (g i-Complex.I • f i)).real {x}) / 4) = 0 at h
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_sub_distrib] at h
    linarith
  constructor
  · exact continuum_sum_restrict_eq_of_atoms _ _ (fun i => continuumEnergyMeasure_finite _ _ _ _) (fun i => continuumEnergyMeasure_finite _ _ _ _)
      s (Iio 0) hs hst measurableSet_Iio (fun i => hsupp _) (fun i => hsupp _) hreal
  · exact continuum_sum_restrict_eq_of_atoms _ _ (fun i => continuumEnergyMeasure_finite _ _ _ _) (fun i => continuumEnergyMeasure_finite _ _ _ _)
      s (Iio 0) hs hst measurableSet_Iio (fun i => hsupp _) (fun i => hsupp _) himag

end MolecularGround
