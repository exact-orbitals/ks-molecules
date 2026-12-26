module
public import MolecularGround.Analysis.ContinuumMatrixPoleRemoval
public import MolecularGround.Analysis.ContinuumFredholmPathMeromorphic
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMatrixPath_endpoint {S : Type*} (s₀ s₁ : S→ℂ → ContinuumL2)
    (P₀ P₁ : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (Ω₀ Ω₁ : Set ℂ) (hΩ₀ : IsOpen Ω₀) (hΩ₁ : IsOpen Ω₁)
    (hseg₀ : ∀ t∈Icc (0:ℝ) 1,(t:ℂ)∈Ω₀) (hseg₁ : ∀ t∈Icc (0:ℝ) 1,(t:ℂ)∈Ω₁)
    (hP₀ : AnalyticOnNhd ℂ P₀ Ω₀) (hP₁ : AnalyticOnNhd ℂ P₁ Ω₁)
    (hM₀ : ∀ z∈Ω₀,MeromorphicAt (fun w=>Ring.inverse (P₀ w)) z)
    (hM₁ : ∀ z∈Ω₁,(∀ᶠ w in 𝓝[≠] z,IsUnit (P₁ w)) ∧ MeromorphicAt (fun w=>Ring.inverse (P₁ w)) z)
    (hs₀ : ∀ i,AnalyticOnNhd ℂ (s₀ i) univ) (hs₁ : ∀ i,AnalyticOnNhd ℂ (s₁ i) univ)
    (hlocal : ∀ i j, ∀ᶠ z in 𝓝 (0:ℂ),continuumMatrixResolvent (P₀ z) (s₀ i z) (s₀ j z)=
      continuumMatrixResolvent (P₁ z) (s₁ i z) (s₁ j z))
    (hDense : ∀ u : ContinuumL2,(∀ j,continuumMatrixBilinear (s₁ j 1) u=0)→u=0)
    (hEnd : IsUnit (P₀ 1)) :
    IsUnit (P₁ 1) ∧ ∀ i j,continuumMatrixResolvent (P₀ 1) (s₀ i 1) (s₀ j 1)=
      continuumMatrixResolvent (P₁ 1) (s₁ i 1) (s₁ j 1) := by
  let U := Ω₀∩Ω₁
  let Ω := connectedComponentIn U 0
  let J := Complex.ofReal '' Icc (0:ℝ) 1
  have hJ : IsPreconnected J := isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have hJ0 : (0:ℂ)∈J := ⟨0,by simp,by simp⟩
  have hJU : J⊆U := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hseg₀ t ht,hseg₁ t ht⟩
  have hJΩ : J⊆Ω := hJ.subset_connectedComponentIn hJ0 hJU
  have hΩU : Ω⊆U := connectedComponentIn_subset U 0
  have h0 : (0:ℂ)∈Ω := hJΩ hJ0
  have h1 : (1:ℂ)∈Ω := hJΩ ⟨1,by simp,by simp⟩
  have h1₀ := (hΩU h1).1
  have h1₁ := (hΩU h1).2
  have hEq (i j : S) : ∀ᶠ z in 𝓝[≠] (1:ℂ),continuumMatrixResolvent (P₀ z) (s₀ i z) (s₀ j z)=
      continuumMatrixResolvent (P₁ z) (s₁ i z) (s₁ j z) := by
    apply continuum_meromorphic_identity _ _ Ω isPreconnected_connectedComponentIn
      (fun z hz=>continuumMatrixResolvent_meromorphicAt (hM₀ z (hΩU hz).1) (hs₀ i z (mem_univ _)) (hs₀ j z (mem_univ _)))
      (fun z hz=>continuumMatrixResolvent_meromorphicAt (hM₁ z (hΩU hz).2).2 (hs₁ i z (mem_univ _)) (hs₁ j z (mem_univ _)))
      0 h0 (hlocal i j) 1 h1
  have hEq' (i j : S) : (fun z=>continuumMatrixResolvent (P₀ z) (s₀ i z) (s₀ j z))=ᶠ[𝓝[≠] (1:ℂ)]
      (fun z=>continuumMatrixResolvent (P₁ z) (s₁ i z) (s₁ j z)) := hEq i j
  have hC₀ (i j : S) : ContinuousAt (fun z=>continuumMatrixResolvent (P₀ z) (s₀ i z) (s₀ j z)) 1 := by
    exact continuumMatrixOperator_continuousAt
      ((differentiableAt_inverse hEnd).comp 1 (hP₀ 1 h1₀).differentiableAt).continuousAt
      (hs₀ i 1 (mem_univ _)).continuousAt (hs₀ j 1 (mem_univ _)).continuousAt
  have hEnd₁ := continuumMatrixPole_remove s₁ P₁ 1 (hP₁ 1 h1₁).continuousAt
    (hM₁ 1 h1₁).2 (hM₁ 1 h1₁).1 (fun j=>(hs₁ j 1 (mem_univ _)).continuousAt)
    hDense (fun i j=>⟨_,hC₀ i j,(hEq' i j).symm⟩)
  refine ⟨hEnd₁,?_⟩
  intro i j
  have hC₁ : ContinuousAt (fun z=>continuumMatrixResolvent (P₁ z) (s₁ i z) (s₁ j z)) 1 :=
    continuumMatrixOperator_continuousAt
      ((differentiableAt_inverse hEnd₁).comp 1 (hP₁ 1 h1₁).differentiableAt).continuousAt
      (hs₁ i 1 (mem_univ _)).continuousAt (hs₁ j 1 (mem_univ _)).continuousAt
  exact tendsto_nhds_unique ((hC₀ i j).tendsto.mono_left nhdsWithin_le_nhds)
    ((hC₁.tendsto.mono_left nhdsWithin_le_nhds).congr' (hEq' i j).symm)

end MolecularGround
