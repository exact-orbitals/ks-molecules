module
public import Mathlib
open Filter Set Metric Topology
@[expose] public noncomputable section
namespace MolecularGround

private def continuumGermGood (F : ℂ→ℂ) : Set ℂ := {z | ∀ᶠ w in 𝓝[≠] z,F w=0}
private def continuumGermBad (F : ℂ→ℂ) : Set ℂ := {z | ∀ᶠ w in 𝓝[≠] z,F w≠0}

private theorem continuumPuncturedGerm_open (p : ℂ→Prop) :
    IsOpen {z | ∀ᶠ w in 𝓝[≠] z,p w} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hz' : ∀ᶠ w in 𝓝 z,w≠z→p w := eventually_nhdsWithin_iff.1 hz
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.1 hz'
  apply Filter.mem_of_superset (ball_mem_nhds z hr)
  intro w hw
  by_cases heq : w=z
  · simpa [heq] using hz
  · have hb : ∀ᶠ u in 𝓝 w,u∈ball z r := isOpen_ball.mem_nhds hw
    have hn : ∀ᶠ u in 𝓝 w,u≠z := isClosed_singleton.isOpen_compl.mem_nhds heq
    have hgood : ∀ᶠ u in 𝓝 w,p u := by
      filter_upwards [hb,hn] with u hu hnu
      exact hball hu hnu
    exact hgood.filter_mono nhdsWithin_le_nhds

private theorem continuumGermGood_bad_disjoint (F : ℂ→ℂ) :
    Disjoint (continuumGermGood F) (continuumGermBad F) := by
  apply Set.disjoint_left.2
  intro z hg hb
  have hg' : ∀ᶠ w in 𝓝[≠] z,F w=0 := hg
  have hb' : ∀ᶠ w in 𝓝[≠] z,F w≠0 := hb
  obtain ⟨w,hw,hn⟩ := (hg'.and hb').exists
  exact hn hw

theorem continuum_meromorphic_zero_or_near_nonzero (F : ℂ→ℂ) (z : ℂ) (hF : MeromorphicAt F z) :
    (∀ᶠ w in 𝓝[≠] z,F w=0) ∨ (∀ᶠ w in 𝓝[≠] z,F w≠0) := by
  obtain ⟨k,g,hg,he⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.1 hF
  by_cases hg0 : ∀ᶠ w in 𝓝 z,g w=0
  · left
    filter_upwards [he,hg0.filter_mono nhdsWithin_le_nhds] with w hw hw0
    rw [hw,hw0,smul_zero]
  · right
    obtain ⟨m,Q,hQ,hQnz,hEq⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hg0
    have hNear : ∀ᶠ w in 𝓝 z,Q w≠0 :=
      hQ.continuousAt.eventually (isOpen_ne.mem_nhds hQnz)
    filter_upwards [he,hEq.filter_mono nhdsWithin_le_nhds,hNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({z}ᶜ : Set ℂ)) (a:=z)] with w hw hq hn hne
    have hne' : w≠z := by simpa using hne
    rw [hw,hq,smul_eq_mul,smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.mpr hne'))
      (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne')) hn)

/-- Identity of meromorphic germs, irrespective of the values assigned at
isolated singular points. -/
theorem continuum_meromorphic_identity (F G : ℂ→ℂ) (Ω : Set ℂ)
    (hΩ : IsPreconnected Ω) (hF : ∀ z∈Ω,MeromorphicAt F z) (hG : ∀ z∈Ω,MeromorphicAt G z)
    (z₀ : ℂ) (hz₀ : z₀∈Ω) (hEq : F=ᶠ[𝓝 z₀] G) :
    ∀ z∈Ω,F=ᶠ[𝓝[≠] z] G := by
  let U := fun z=>F z-G z
  have hcover : Ω⊆continuumGermGood U∪continuumGermBad U := by
    intro z hz
    exact continuum_meromorphic_zero_or_near_nonzero U z ((hF z hz).fun_sub (hG z hz))
  have hstart : z₀∈continuumGermGood U := by
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds] with w hw
    exact sub_eq_zero.mpr hw
  have hn : z₀∉continuumGermBad U :=
    fun hb=>(Set.disjoint_left.mp (continuumGermGood_bad_disjoint U)) hstart hb
  have hs := IsPreconnected.subset_or_subset
    (continuumPuncturedGerm_open (fun z=>U z=0)) (continuumPuncturedGerm_open (fun z=>U z≠0))
    (continuumGermGood_bad_disjoint U) hcover hΩ
  have hg := hs.resolve_right (fun h=>hn (h hz₀))
  intro z hz
  have hh : ∀ᶠ w in 𝓝[≠] z,U w=0 := hg hz
  exact hh.mono fun w hw=>sub_eq_zero.mp hw

end MolecularGround
