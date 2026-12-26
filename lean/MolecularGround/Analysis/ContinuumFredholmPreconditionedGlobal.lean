module

public import MolecularGround.Analysis.ContinuumFredholmPreconditioned

/-! Connected-domain analytic Fredholm alternative: a single invertible point
precludes an open singular component, so every singularity is isolated. -/

open Filter Topology Set Metric

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def continuumPreconditionedGood (K : ℂ → H →L[ℂ] H) : Set ℂ :=
  {z | ∀ᶠ w in 𝓝[≠] z, IsUnit (K w)}
private def continuumPreconditionedBad (K : ℂ → H →L[ℂ] H) : Set ℂ :=
  {z | ∀ᶠ w in 𝓝 z, ¬ IsUnit (K w)}

private theorem continuumPreconditionedGood_open (K : ℂ → H →L[ℂ] H) : IsOpen (continuumPreconditionedGood K) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hz' : ∀ᶠ w in 𝓝 z, w ≠ z → IsUnit (K w) :=
    eventually_nhdsWithin_iff.1 hz
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.1 hz'
  apply Filter.mem_of_superset (ball_mem_nhds z hr)
  intro w hw
  by_cases heq : w = z
  · simpa [heq] using hz
  · have hb : ∀ᶠ u in 𝓝 w, u ∈ ball z r := isOpen_ball.mem_nhds hw
    have hn : ∀ᶠ u in 𝓝 w, u ≠ z := isClosed_singleton.isOpen_compl.mem_nhds heq
    have hgood : ∀ᶠ u in 𝓝 w, IsUnit (K u) := by
      filter_upwards [hb,hn] with u hu hnu
      exact hball hu hnu
    exact hgood.filter_mono nhdsWithin_le_nhds

private theorem continuumPreconditionedBad_open (K : ℂ → H →L[ℂ] H) : IsOpen (continuumPreconditionedBad K) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hz' : ∀ᶠ w in 𝓝 z, ¬ IsUnit (K w) := hz
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.1 hz'
  apply Filter.mem_of_superset (ball_mem_nhds z hr)
  intro w hw
  change ∀ᶠ u in 𝓝 w, ¬ IsUnit (K u)
  filter_upwards [isOpen_ball.mem_nhds hw] with u hu
  exact hball hu

private theorem continuumPreconditionedGood_bad_disjoint (K : ℂ → H →L[ℂ] H) :
    Disjoint (continuumPreconditionedGood K) (continuumPreconditionedBad K) := by
  apply Set.disjoint_left.2
  intro z hg hb
  have hg' : ∀ᶠ w in 𝓝[≠] z, IsUnit (K w) := hg
  have hb' : ∀ᶠ w in 𝓝 z, ¬ IsUnit (K w) := hb
  obtain ⟨w,hw,hwn⟩ := (hg'.and (hb'.filter_mono nhdsWithin_le_nhds)).exists
  exact hwn hw

/-- A norm-analytic family admitting a locally invertible compact correction
at each point has a meromorphic inverse if it is invertible at one point. -/
theorem continuum_global_preconditioned_fredholm (K : ℂ → H →L[ℂ] H) (Ω : Set ℂ)
    (hΩ : IsPreconnected Ω) (hK : AnalyticOnNhd ℂ K Ω)
    (hc : ∀ z ∈ Ω, ∃ Q C : H→L[ℂ] H,IsUnit Q ∧ IsCompactOperator C ∧ IsUnit (Q*K z+C))
    (z₀ : ℂ) (hz₀ : z₀ ∈ Ω) (hi : IsUnit (K z₀)) :
    ∀ z ∈ Ω, (∀ᶠ w in 𝓝[≠] z, IsUnit (K w)) ∧ MeromorphicAt (fun w=>Ring.inverse (K w)) z := by
  have hAlt : ∀ z∈Ω, (∀ᶠ w in 𝓝 z,¬IsUnit (K w)) ∨
    ((∀ᶠ w in 𝓝[≠] z,IsUnit (K w)) ∧ MeromorphicAt (fun w=>Ring.inverse (K w)) z) := by
    intro z hz
    obtain ⟨Q,C,hQ,hC,hS⟩ := hc z hz
    exact continuum_local_preconditioned_fredholm K z (hK z hz) Q C hQ hC hS
  have hcover : Ω ⊆ continuumPreconditionedGood K ∪ continuumPreconditionedBad K := by
    intro z hz
    rcases hAlt z hz with hb | hg
    · exact Or.inr hb
    · exact Or.inl hg.1
  have hng : z₀ ∉ continuumPreconditionedBad K := by
    intro hb
    have hb' : ∀ᶠ w in 𝓝 z₀, ¬ IsUnit (K w) := hb
    exact hb'.self_of_nhds hi
  have hsplit := IsPreconnected.subset_or_subset (continuumPreconditionedGood_open K)
    (continuumPreconditionedBad_open K) (continuumPreconditionedGood_bad_disjoint K) hcover hΩ
  have hg : Ω ⊆ continuumPreconditionedGood K := hsplit.resolve_right (fun h => hng (h hz₀))
  intro z hz
  rcases hAlt z hz with hb|hgood
  · exact False.elim ((Set.disjoint_left.mp (continuumPreconditionedGood_bad_disjoint K)) (hg hz) hb)
  · exact hgood

end MolecularGround
