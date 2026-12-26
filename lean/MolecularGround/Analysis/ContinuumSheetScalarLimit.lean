module
public import MolecularGround.Analysis.ContinuumSheetScalarTail
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
theorem continuumSheetScalar_uniform_limit (V : ℕ → ℂ → ContinuumL2) (S : Set ℂ) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (f : ContinuumL2) (κ M I R₀ : ℝ)
    (hκ : 0 < κ) (hM : 0 ≤ M)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume)
    (hNested : ∀ n m,n ≤ m → ∀ z∈S,continuumBallMultiplier (L n) (V m z)=V n z)
    (hOuter : ∀ n z,z∈S → ∀ᵐ x : R3,R₀ ≤ ‖x‖ → ‖V n z x‖ ≤ M*Real.exp (κ*‖x‖/2))
    (hInner : ∀ n z,z∈S → ‖continuumBallMultiplier R₀ (V n z)‖ ≤ I) :
    ∃ A : ℂ → ℂ,
      TendstoUniformlyOn (fun n z=>continuumMatrixBilinear f (V n z)) A atTop S ∧
      ∀ z∈S, ‖A z‖ ≤ ‖f‖*I+M*(∫ x,Real.exp (κ*‖x‖/2)*‖f x‖) := by
  classical
  let F := fun x : R3=>Real.exp (κ*‖x‖/2)*‖f x‖
  let B := fun n z=>continuumMatrixBilinear f (V n z)
  let tail := fun n=>M*(∫ x in {x : R3 | L n ≤ ‖x‖},F x)
  have hTail : Tendsto tail atTop (𝓝 0) := by
    have ht := continuumSheetTailIntegral_tendsto L hL F (continuumSheetWeightedPairing_integrable f κ hκ hf) (fun x=>by unfold F;positivity)
    simpa [tail] using (tendsto_const_nhds (x:=M)).mul ht
  have hPair (n m : ℕ) (hnm : n ≤ m) (hn : R₀ ≤ L n) (z : ℂ) (hz : z∈S) :
      dist (B m z) (B n z)≤tail n := by
    rw [dist_eq_norm]
    have h := continuumSheetScalar_tail f (V m z) κ M R₀ (L n) hκ hM hn hf (hOuter m z hz)
    rw [hNested n m hnm z hz] at h
    exact h
  have hUC (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N,∀ n ≥ N,∀ z∈S, dist (B m z) (B n z)<ε := by
    have hSmall := hTail.eventually (gt_mem_nhds hε)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hSmall.and (hL.eventually_ge_atTop R₀))
    refine ⟨N,fun m hm n hn z hz=>?_⟩
    by_cases hnm : n ≤ m
    · exact (hPair n m hnm (hN n hn).2 z hz).trans_lt (hN n hn).1
    · rw [dist_comm]
      exact (hPair m n (le_of_not_ge hnm) (hN m hm).2 z hz).trans_lt (hN m hm).1
  have hLim (z : ℂ) (hz : z∈S) : ∃ a : ℂ,Tendsto (fun n=>B n z) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hUC ε hε
    exact ⟨N,fun m hm n hn=>hN m hm n hn z hz⟩
  let A := fun z : ℂ=>if hz : z∈S then Classical.choose (hLim z hz) else 0
  have hA (z : ℂ) (hz : z∈S) : Tendsto (fun n=>B n z) atTop (𝓝 (A z)) := by
    simpa [A,hz] using Classical.choose_spec (hLim z hz)
  refine ⟨A,?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hUC (ε/2) (by positivity)
    apply eventually_atTop.mpr
    refine ⟨N,fun n hn z hz=>?_⟩
    have ht := (hA z hz).dist (tendsto_const_nhds (x:=B n z))
    exact (le_of_tendsto ht (eventually_atTop.mpr ⟨N,fun m hm=>(hN m hm n hn z hz).le⟩)).trans_lt (by linarith)
  · intro z hz
    exact le_of_tendsto' (hA z hz).norm (fun n=>continuumSheetScalar_bound f (V n z) κ M I R₀ hκ hM hf (hOuter n z hz) (hInner n z hz))

theorem continuumSheetScalar_analytic_limit (V : ℕ → ℂ → ContinuumL2) (S U : Set ℂ) (hU : IsOpen U) (hSU : S⊆U)
    (T : Set ℂ) (hT : IsOpen T) (hTS : T⊆S) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (f : ContinuumL2) (κ M I R₀ : ℝ)
    (hκ : 0 < κ) (hM : 0 ≤ M)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume)
    (hAnalytic : ∀ n,AnalyticOnNhd ℂ (V n) U)
    (hNested : ∀ n m,n ≤ m → ∀ z∈S,continuumBallMultiplier (L n) (V m z)=V n z)
    (hOuter : ∀ n z,z∈S → ∀ᵐ x : R3,R₀ ≤ ‖x‖ → ‖V n z x‖ ≤ M*Real.exp (κ*‖x‖/2))
    (hInner : ∀ n z,z∈S → ‖continuumBallMultiplier R₀ (V n z)‖ ≤ I) :
    ∃ A : ℂ → ℂ, ContinuousOn A S ∧ DifferentiableOn ℂ A T ∧
      TendstoUniformlyOn (fun n z=>continuumMatrixBilinear f (V n z)) A atTop S ∧
      ∀ z∈S, ‖A z‖ ≤ ‖f‖*I+M*(∫ x,Real.exp (κ*‖x‖/2)*‖f x‖) := by
  obtain ⟨A,hA,hB⟩ := continuumSheetScalar_uniform_limit V S L hL f κ M I R₀ hκ hM hf hNested hOuter hInner
  have hBA (n : ℕ) : AnalyticOnNhd ℂ (fun z=>continuumMatrixBilinear f (V n z)) U :=
    continuumMatrixBilinear_analytic hU analyticOnNhd_const (hAnalytic n)
  refine ⟨A,hA.continuousOn (Eventually.of_forall (fun n=>(hBA n).continuousOn.mono hSU)).frequently,?_,hA,hB⟩
  exact (hA.mono hTS).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n=>(hBA n).differentiableOn.mono (hTS.trans hSU)) hT

end MolecularGround
