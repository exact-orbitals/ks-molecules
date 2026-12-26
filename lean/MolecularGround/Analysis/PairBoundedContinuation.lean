module
public import MolecularGround.Analysis.PairCompactDirections
public import MolecularGround.Analysis.PairBoundedAngularComposition
public import MolecularGround.Analysis.PairProjectedSource

/-!
# The continuation on a cone with compact directions

Each pair of directions has an open cone around it whose unit vectors lie in a compact set. There
the continued coordinates of every order have one bound for the logarithms at the right end.
-/

open Filter Topology Metric MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ}

lemma pairUnit_smul {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ ι) :
    pairUnit (s • x) = pairUnit x := by
  rw [pairUnit, pairUnit, norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
  congr 1
  field_simp

lemma analyticAt_pairUnit_prod {a : Config m × Config 1} (ha : a ∈ pairNonparallel m) :
    AnalyticAt ℝ (fun a : Config m × Config 1 => (pairUnit a.1, pairUnit a.2)) a :=
  ((pairUnit_analyticAt _ ha.1).comp_of_eq analyticAt_fst rfl).prod
    ((pairUnit_analyticAt _ ha.2.1).comp_of_eq analyticAt_snd rfl)

/-- Around each point of an open cone of pairs there is a smaller open cone whose unit vectors lie
in a compact subset. -/
lemma exists_cone_compact_directions {V : Set (Config m × Config 1)} (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V)
    {a₀ : Config m × Config 1} (ha₀ : a₀ ∈ V) :
    ∃ K ⊆ V, IsCompact K ∧ ∃ V₁ ⊆ V, IsOpen V₁ ∧ a₀ ∈ V₁ ∧
      (∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V₁, (s • a.1, t • a.2) ∈ V₁) ∧
      ∀ a ∈ V₁, (pairUnit a.1, pairUnit a.2) ∈ K := by
  have hu : (pairUnit a₀.1, pairUnit a₀.2) ∈ V := hs _ _ (inv_pos.2 (norm_pos_iff.2 (hV' ha₀).1))
    (inv_pos.2 (norm_pos_iff.2 (hV' ha₀).2.1)) _ ha₀
  have huc : ContinuousOn (fun a : Config m × Config 1 => (pairUnit a.1, pairUnit a.2)) V :=
    fun a ha => (analyticAt_pairUnit_prod (hV' ha)).continuousAt.continuousWithinAt
  obtain ⟨K, hK, hKu, hKV⟩ := exists_compact_subset hV hu
  refine ⟨K, hKV, hK, _, Set.inter_subset_left, huc.isOpen_inter_preimage hV isOpen_interior,
    ⟨ha₀, hKu⟩, fun s t h1 h2 a ha => ⟨hs s t h1 h2 a ha.1, ?_⟩, fun a ha => interior_subset ha.2⟩
  simpa only [Set.mem_preimage, pairUnit_smul h1, pairUnit_smul h2] using ha.2

/-- An analytic map of the directions into `V` keeps the class. -/
lemma IsPairAdmissibleRatio.comp_analyticAt {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {V : Set E'}
    {V₁ : Set E} {T : ℝ} {g : E' × ℝ → ℂ} {q : ℤ} (hg : IsPairAdmissibleRatio V T g q)
    {η : E → E'} (hη : ∀ a ∈ V₁, AnalyticAt ℝ η a) (hV : Set.MapsTo η V₁ V) :
    IsPairAdmissibleRatio V₁ T (fun p => g (η p.1, p.2)) q := by
  refine ⟨fun a ha t ht => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨N, α, h, hα, hh, he⟩ := hg.1 _ (hV ha) t ht
    have h1 : AnalyticAt ℝ (fun p : E × ℝ => (η p.1, p.2)) (a, t) :=
      ((hη a ha).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
    exact ⟨N, fun i => α i ∘ η, fun i p => h i (η p.1, p.2),
      fun i => (hα i).comp a (hη a ha).contDiffAt, fun i => (hh i).comp_of_eq h1 rfl,
      h1.continuousAt.eventually he⟩
  · simpa using (hg.2.1 _ (hV ha)).comp_analyticAt (hη a ha) (analyticAt_const (v := 1)) one_pos
  · obtain ⟨N, hN⟩ := hg.2.2 _ (hV ha)
    exact ⟨N, by simpa using hN.comp_analyticAt (hη a ha) (analyticAt_const (v := 1)) one_pos⟩

/-- An admissible function at unit vectors is in the bounded class on a cone whose unit vectors lie
in a compact set. -/
theorem IsPairAdmissiblePolynomial.bounded_comp_unit {V K V₁ : Set (Config m × Config 1)} {T : ℝ}
    {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {q : ℤ} (hf : IsPairAdmissiblePolynomial V T f q)
    (hK : IsCompact K) (hKV : K ⊆ V) (hV₁ : V₁ ⊆ pairNonparallel m)
    (hu : ∀ a ∈ V₁, (pairUnit a.1, pairUnit a.2) ∈ K) :
    IsPairBoundedAdmissiblePolynomial V₁ T
      (fun p => f ((pairUnit p.1.1, pairUnit p.1.2), p.2)) q := by
  obtain ⟨n, M, g, hg, he⟩ := hf.bounded hK hKV
  have h1 : ∀ a ∈ V₁, AnalyticAt ℝ (fun a : Config m × Config 1 =>
      (pairUnit a.1, pairUnit a.2)) a := fun a ha => analyticAt_pairUnit_prod (hV₁ ha)
  exact ⟨n, M, fun j p => g j ((pairUnit p.1.1, pairUnit p.1.2), p.2), fun j =>
    ⟨(hg j).1.comp_analyticAt h1 hu, HasRightLogBound.comp_analyticAt (hg j).2 h1 hu⟩,
    fun a ha => he _ (hu a ha)⟩

end MolecularGround
