module
public import MolecularGround.Analysis.ContinuumFredholmPreconditionedGlobal
open Filter Topology Set Metric
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuum_fredholm_segment (T : ℂ → H→L[ℂ] H) (D : Set ℂ)
    (hD : IsOpen D) (hT : AnalyticOnNhd ℂ T D)
    (hseg : ∀ t∈Icc (0:ℝ) 1,(t:ℂ)∈D)
    (hC : ∀ t∈Icc (0:ℝ) 1,∃ Q C : H→L[ℂ] H,IsUnit Q ∧ IsCompactOperator C ∧ IsUnit (Q*T (t:ℂ)+C))
    (hStart : IsUnit (T 0)) :
    ∃ Ω⊆D, IsOpen Ω ∧ IsPreconnected Ω ∧
      (∀ t∈Icc (0:ℝ) 1,(t:ℂ)∈Ω) ∧
      ∀ z∈Ω, (∀ᶠ w in 𝓝[≠] z,IsUnit (T w)) ∧ MeromorphicAt (fun w=>Ring.inverse (T w)) z := by
  let U : Set ℂ := {z | z∈D ∧ ∃ Q C : H→L[ℂ] H,IsUnit Q ∧ IsCompactOperator C ∧ IsUnit (Q*T z+C)}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨hzD,Q,C,hQ,hC,hQC⟩ := hz
    have hF : AnalyticAt ℂ (fun w=>Q*T w+C) z := (analyticAt_const.fun_mul (hT z hzD)).fun_add analyticAt_const
    have hNear := hF.continuousAt.eventually (Units.isOpen.mem_nhds hQC)
    filter_upwards [hD.mem_nhds hzD,hNear] with w hwD hw
    exact ⟨hwD,Q,C,hQ,hC,hw⟩
  let J : Set ℂ := Complex.ofReal '' Icc (0:ℝ) 1
  have hJ : IsPreconnected J := isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have hJ0 : (0:ℂ)∈J := ⟨0,by simp,by simp⟩
  have hJU : J⊆U := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hseg t ht,hC t ht⟩
  let Ω := connectedComponentIn U 0
  have hJΩ : J⊆Ω := hJ.subset_connectedComponentIn hJ0 hJU
  have hΩU : Ω⊆U := connectedComponentIn_subset U 0
  have hΩD : Ω⊆D := fun z hz=>(hΩU hz).1
  have hΩ0 : (0:ℂ)∈Ω := hJΩ hJ0
  refine ⟨Ω,hΩD,hU.connectedComponentIn,isPreconnected_connectedComponentIn,?_,?_⟩
  · intro t ht
    exact hJΩ ⟨t,ht,rfl⟩
  · exact continuum_global_preconditioned_fredholm T Ω isPreconnected_connectedComponentIn (hT.mono hΩD)
      (fun z hz=>(hΩU hz).2) 0 hΩ0 hStart

end MolecularGround
