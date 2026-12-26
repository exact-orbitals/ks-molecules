module

public import MolecularGround.Analysis.PartialDeriv

/-!
# Cutoffs

Near a compact subset of an open set there is a smooth cutoff that is one (`exists_cutoff_eq_one`).
A function that is smooth near every point, up to a null set, is smooth up to a null set
(`exists_contDiffOn_of_local`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian

public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Set (EuclideanSpace ℝ ι)}

/-- A cutoff that is one near a compact set. -/
lemma exists_cutoff_eq_one (hΩ : IsOpen Ω) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ζ : EuclideanSpace ℝ ι → ℝ, IsTest ζ ∧ tsupport ζ ⊆ Ω ∧
      (∀ x, ζ x ∈ Set.Icc 0 1) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, ζ x = 1 := by
  obtain ⟨K₁, h1, h2, h3⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨K₂, h4, h5, h6⟩ := exists_compact_between h1 hΩ h3
  obtain ⟨ζ, h7, h8, h9, h10⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_interior (s := K₂)) h1.isClosed h5
  have h11 : tsupport ζ ⊆ K₂ := by
    rw [tsupport, h9]
    exact closure_minimal interior_subset h4.isClosed
  exact ⟨ζ, ⟨h7, h4.of_isClosed_subset (isClosed_tsupport ζ) h11⟩, h11.trans h6,
    fun x => h8 (Set.mem_range_self x), interior K₁, isOpen_interior, h2,
    fun x hx => (h10 x).1 (interior_subset hx)⟩

omit [Fintype ι] in
/-- Where a cutoff is one, its derivatives vanish. -/
lemma partialDeriv_eq_zero_of_eq_one [DecidableEq ι] {ζ : EuclideanSpace ℝ ι → ℝ}
    {V : Set (EuclideanSpace ℝ ι)} (hV : IsOpen V) (h : ∀ x ∈ V, ζ x = 1)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ V) (i : ι) : partialDeriv i ζ x = 0 := by
  have h1 : ζ =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [hV.mem_nhds hx] with y hy using h y hy
  rw [partialDeriv, h1.fderiv_eq]
  simp

lemma laplacian_eq_zero_of_eq_one {ζ : EuclideanSpace ℝ ι → ℝ} {V : Set (EuclideanSpace ℝ ι)}
    (hV : IsOpen V) (h : ∀ x ∈ V, ζ x = 1) {x : EuclideanSpace ℝ ι} (hx : x ∈ V) : Δ ζ x = 0 := by
  have h1 : ζ =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [hV.mem_nhds hx] with y hy using h y hy
  rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds, InnerProductSpace.laplacian_const]
  rfl

/-- Smooth functions that agree almost everywhere with `f` near every point of `Ω` fit together. -/
lemma exists_contDiffOn_of_local {f : EuclideanSpace ℝ ι → F} (h : ∀ x ∈ Ω, ∃ V, IsOpen V ∧ x ∈ V ∧
    ∃ G : EuclideanSpace ℝ ι → F, ContDiff ℝ ∞ G ∧ ∀ᵐ y, y ∈ V → f y = G y) :
    ∃ f', ContDiffOn ℝ ∞ f' Ω ∧ ∀ᵐ x, x ∈ Ω → f x = f' x := by
  classical
  choose! V hV hxV G hG hf using h
  have h1 : ∀ x ∈ Ω, ∀ y ∈ V x, y ∈ Ω → G y y = G x y := fun x hx y hy hy' => by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (U := V x ∩ V y) ?_ ((hV x hx).inter (hV y hy'))
      (hG y hy').continuous.continuousOn (hG x hx).continuous.continuousOn ⟨hy, hxV y hy'⟩
    refine (ae_restrict_iff' ((hV x hx).inter (hV y hy')).measurableSet).2 ?_
    filter_upwards [hf x hx, hf y hy'] with z hz hz' hzV
    rw [← hz hzV.1, hz' hzV.2]
  refine ⟨fun y => G y y, fun x hx => ?_, ?_⟩
  · refine (hG x hx).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hV x hx).mem_nhds (hxV x hx))] with y hy hy'
    exact h1 x hx y hy' hy
  · refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨hx', -⟩ := Classical.not_imp.1 hx
    refine ⟨_, inter_mem_nhdsWithin _ ((hV x hx').mem_nhds (hxV x hx')),
      measure_mono_null ?_ (hf x hx')⟩
    rintro y ⟨hy, hyV⟩ hy'
    obtain ⟨h2, h3⟩ := Classical.not_imp.1 hy
    exact h3 ((hy' hyV).trans (h1 x hx' y hyV h2).symm)

end MolecularGround
