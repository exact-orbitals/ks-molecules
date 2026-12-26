module

public import MolecularGround.Analysis.LocalDerivativeEquation

/-!
# Properties of test functions that are local

A statement about test functions that is true for sums holds for all test functions with support in
an open set, if every point of the set has a neighborhood such that it holds for test functions with
support there (`IsTest.induction_on_cover`). The weak gradient of a function on an open set depends
only on the function on this set (`HasH1Gradient.ae_eq_of_ae_eq_on`).
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Set (EuclideanSpace ℝ ι)}

/-- **From small supports to all supports.** -/
theorem IsTest.induction_on_cover {P : (EuclideanSpace ℝ ι → ℝ) → Prop} (h0 : P fun _ => 0)
    (hadd : ∀ η η', IsTest η → IsTest η' → P η → P η' → P fun x => η x + η' x)
    (hloc : ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ η, IsTest η → tsupport η ⊆ U → P η)
    {η : EuclideanSpace ℝ ι → ℝ} (hη : IsTest η) (hs : tsupport η ⊆ Ω) : P η := by
  let Q : Set (EuclideanSpace ℝ ι) → Prop := fun S =>
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ η, IsTest η → tsupport η ⊆ U → P η
  suffices hQ : Q (tsupport η) by
    obtain ⟨U, -, h1, h2⟩ := hQ
    exact h2 η hη h1
  refine hη.compact.isCompact.induction_on (p := Q) ⟨∅, isOpen_empty, subset_rfl, fun η _ h => ?_⟩
    ?_ ?_ fun x hx => ?_
  · have h1 : η = fun _ => 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 h)
    rwa [h1]
  · rintro S S' hS ⟨U, h1, h2, h3⟩
    exact ⟨U, h1, hS.trans h2, h3⟩
  · rintro S S' ⟨U, h1, h2, h3⟩ ⟨U', h1', h2', h3'⟩
    refine ⟨U ∪ U', h1.union h1', union_subset_union h2 h2', fun η hη hs => ?_⟩
    obtain ⟨ζ, z1, z2, -, W, z3, z4, z5⟩ := exists_cutoff_eq_one h1
      (hη.compact.isCompact.diff h1') fun x hx => (hs hx.1).resolve_right hx.2
    have h4 : P fun x => ζ x * η x := h3 _ ⟨z1.smooth.mul hη.smooth, z1.compact.mul_right⟩
      (tsupport_mul_subset_left.trans z2)
    have h5 : P fun x => (1 - ζ x) * η x := by
      refine h3' _ ⟨(contDiff_const.sub z1.smooth).mul hη.smooth, hη.compact.mul_left⟩
        fun x hx => ?_
      have h6 : x ∈ tsupport η := tsupport_mul_subset_right hx
      have h7 : x ∉ W := by
        have h7 : Function.support (fun x => (1 - ζ x) * η x) ⊆ Wᶜ := fun y hy hyW =>
          hy (by simp [z5 y hyW])
        exact closure_minimal h7 z3.isClosed_compl hx
      exact by_contra fun h => h7 (z4 ⟨h6, h⟩)
    have h6 := hadd _ _ ⟨z1.smooth.mul hη.smooth, z1.compact.mul_right⟩
      ⟨(contDiff_const.sub z1.smooth).mul hη.smooth, hη.compact.mul_left⟩ h4 h5
    simpa only [← add_mul, add_sub_cancel, one_mul] using h6
  · obtain ⟨U, h1, h2, h3⟩ := hloc x (hs hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2), U, h1, subset_rfl, h3⟩

/-- **The weak gradient is local.** -/
theorem HasH1Gradient.ae_eq_of_ae_eq_on {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f f' : EuclideanSpace ℝ ι → F}
    {g g' : ι → EuclideanSpace ℝ ι → F} (h : HasH1Gradient f g) (h' : HasH1Gradient f' g')
    (hΩ : IsOpen Ω) (hf : ∀ᵐ x, x ∈ Ω → f x = f' x) (i : ι) : ∀ᵐ x, x ∈ Ω → g i x = g' i x := by
  have h1 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => g i x - g' i x)
    ((((h.memLp_gradient i).sub (h'.memLp_gradient i)).locallyIntegrable
      one_le_two).locallyIntegrableOn _) fun η h2 h3 h4 => by
    have hη : IsTest η := ⟨h2, h3⟩
    simp only [smul_sub]
    rw [integral_sub (L2Limit.integrable_smul hη.memLp (h.memLp_gradient i))
      (L2Limit.integrable_smul hη.memLp (h'.memLp_gradient i)), sub_eq_zero, ← neg_inj,
      ← h.weak η hη i, ← h'.weak η hη i]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ]
    · have h5 : x ∉ tsupport (partialDeriv i η) := fun h =>
        hxΩ (h4 (tsupport_partialDeriv η i h))
      rw [image_eq_zero_of_notMem_tsupport h5, zero_smul, zero_smul]
  filter_upwards [h1] with x hx hxΩ using sub_eq_zero.1 (hx hxΩ)

end MolecularGround
