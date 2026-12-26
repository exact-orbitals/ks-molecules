module
public import MolecularGround.Analysis.ContinuumFredholmMeromorphic
open Filter Topology Set Metric
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuum_local_preconditioned_fredholm (T : ℂ → H→L[ℂ] H)
    (z : ℂ) (hT : AnalyticAt ℂ T z)
    (Q C : H→L[ℂ] H) (hQ : IsUnit Q) (hC : IsCompactOperator C)
    (hS : IsUnit (Q*T z+C)) :
    (∀ᶠ w in 𝓝 z,¬IsUnit (T w)) ∨
      ((∀ᶠ w in 𝓝[≠] z,IsUnit (T w)) ∧ MeromorphicAt (fun w=>Ring.inverse (T w)) z) := by
  let S := fun w=>Q*T w+C
  let R := fun w=>Ring.inverse (S w)
  let K := fun w=>R w*C
  have hSa : AnalyticAt ℂ S z := (analyticAt_const.fun_mul hT).fun_add analyticAt_const
  have hRa : AnalyticAt ℂ R z := by
    have h := analyticAt_inverse (𝕜:=ℂ) hS.unit
    rw [hS.unit_spec] at h
    change AnalyticAt ℂ Ring.inverse (S z) at h
    exact h.comp hSa
  have hKa : AnalyticAt ℂ K z := hRa.fun_mul analyticAt_const
  have hKc : IsCompactOperator (K z) := hC.clm_comp (R z)
  have hNear : ∀ᶠ w in 𝓝 z,IsUnit (S w) := hSa.continuousAt.eventually (Units.isOpen.mem_nhds hS)
  have hfac : ∀ᶠ w in 𝓝 z,Q*T w=S w*(1-K w) := by
    filter_upwards [hNear] with w hw
    have hi : S w*R w=1 := Ring.mul_inverse_cancel _ hw
    change Q*T w=S w*(1-R w*C)
    rw [mul_sub,mul_one,←mul_assoc,hi,one_mul]
    unfold S
    abel
  have heq : ∀ᶠ w in 𝓝 z,(IsUnit (T w) ↔ IsUnit (1-K w)) := by
    filter_upwards [hfac,hNear] with w hf hs
    rw [←hQ.mul_left_iff,hf,hs.mul_left_iff]
  rcases continuum_local_analytic_fredholm_alternative K z hKa hKc with hb|hg
  · left
    filter_upwards [heq,hb] with w hw hn
    exact fun h=>hn (hw.mp h)
  · right
    have hg' : ∀ᶠ w in 𝓝[≠] z,IsUnit (T w) := by
      filter_upwards [heq.filter_mono nhdsWithin_le_nhds,hg] with w hw h
      exact hw.mpr h
    refine ⟨hg',?_⟩
    have hm := continuum_local_analytic_fredholm_meromorphic K z hKa hKc hg
    have hR_Q : AnalyticAt ℂ (fun w=>R w*Q) z := hRa.fun_mul analyticAt_const
    have hM : MeromorphicAt (fun w=>Ring.inverse (1-K w)*(R w*Q)) z := by
      rcases MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.1 hm with ⟨n,g,ha,he⟩
      apply MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.2
      refine ⟨n,fun w=>g w*(R w*Q),ha.fun_mul hR_Q,?_⟩
      filter_upwards [he] with w hw
      rw [hw,smul_mul_assoc]
    apply hM.congr
    filter_upwards [hfac.filter_mono nhdsWithin_le_nhds,hNear.filter_mono nhdsWithin_le_nhds,hg',hg] with w hf hs ht hk
    have hEq : T w=Ring.inverse Q*(S w*(1-K w)) := by
      rw [←hf,←mul_assoc,Ring.inverse_mul_cancel _ hQ,one_mul]
    rw [hEq,Ring.inverse_mul (Or.inr (hs.mul hk)),Ring.inverse_mul (Or.inl hs),←mul_assoc]
    have hQinv : IsUnit (Ring.inverse Q) := by
      obtain ⟨u,rfl⟩ := hQ
      rw [Ring.inverse_unit]
      exact u⁻¹.isUnit
    rw [Ring.inverse_inverse hQ]

end MolecularGround
