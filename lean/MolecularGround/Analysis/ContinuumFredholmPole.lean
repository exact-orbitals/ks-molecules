module

public import MolecularGround.Analysis.ContinuumFredholmMeromorphic
public import MolecularGround.Analysis.ContinuumFredholmCoercive

/-! The pole-removal algebra behind changing the contour. A nonzero
leading Laurent coefficient must have range inside the kernel of the
limiting contour operator and must annihilate its range. Observation
on an interior source space, combined with unique continuation on
both kernel and adjoint kernel, therefore excludes a pole.

The two unique continuation implications are explicit hypotheses of
this abstract lemma. They are not asserted for the molecular contour
here. -/

open Filter Topology Set
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Meromorphic operator functions either have an analytic extension or
a positive-order pole with nonzero analytic leading numerator. -/
theorem continuum_meromorphic_pole_dichotomy (A : ℂ → H →L[ℂ] H) (z₀ : ℂ)
    (hm : MeromorphicAt A z₀) :
    (∃ A' : ℂ → H →L[ℂ] H, AnalyticAt ℂ A' z₀ ∧ A =ᶠ[𝓝[≠] z₀] A') ∨
      ∃ n : ℕ, 0 < n ∧ ∃ G : ℂ → H →L[ℂ] H, AnalyticAt ℂ G z₀ ∧
        G z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] z₀, G z=((z-z₀)^n) • A z := by
  obtain ⟨k,g,hg,he⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.1 hm
  by_cases hzero : ∀ᶠ z in 𝓝 z₀, g z=0
  · left
    refine ⟨fun _ => 0,analyticAt_const,?_⟩
    filter_upwards [he,hzero.filter_mono nhdsWithin_le_nhds] with z hz hg
    rw [hz,hg,smul_zero]
  · obtain ⟨m,Q,hQ,hQnz,hEq⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hzero
    let l : ℤ := k+(m:ℤ)
    have hneq : ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ := self_mem_nhdsWithin
    have hr : ∀ᶠ z in 𝓝[≠] z₀, A z=(z-z₀)^l • Q z := by
      filter_upwards [he,hEq.filter_mono nhdsWithin_le_nhds,hneq] with z hz hq hnz
      rw [hz,hq,smul_smul,← zpow_natCast,← zpow_add₀ (sub_ne_zero.2 hnz)]
    by_cases hl : 0 ≤ l
    · left
      let n := l.toNat
      have hn : (n:ℤ)=l := Int.toNat_of_nonneg hl
      refine ⟨fun z => (z-z₀)^n • Q z,
        ((analyticAt_id.fun_sub analyticAt_const).fun_pow n).fun_smul hQ, ?_⟩
      filter_upwards [hr] with z hz
      rw [hz,← hn,zpow_natCast]
    · right
      let n := (-l).toNat
      have hn : (n:ℤ)=-l := Int.toNat_of_nonneg (by omega)
      have hnpos : 0 < n := by omega
      refine ⟨n,hnpos,Q,hQ,hQnz,?_⟩
      filter_upwards [hr,hneq] with z hz hne
      rw [hz,smul_smul,← zpow_natCast,← zpow_add₀ (sub_ne_zero.2 hne),hn]
      simp

end MolecularGround
