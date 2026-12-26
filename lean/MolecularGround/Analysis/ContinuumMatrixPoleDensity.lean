module
public import MolecularGround.Analysis.ContinuumMatrixTestDensity
public import MolecularGround.Analysis.ContinuumMatrixMeromorphic
public import MolecularGround.Analysis.ContinuumFredholmPhysical
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMatrixOperator_zero_of_dense_pairs
    {S : Type*} (s : S → ContinuumL2)
    (hDense : ∀ u : ContinuumL2,(∀ j,continuumMatrixBilinear (s j) u=0)→u=0)
    (A : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (hZero : ∀ i j,continuumMatrixOperator A (s i) (s j)=0) :
    A=0 := by
  let J := continuumPhysicalH1Jet none
  have hA (i : S) : A (J.adjoint (s i))=0 := by
    apply continuumPhysicalH1Jet_injective
    rw [map_zero]
    apply hDense
    intro j
    exact hZero i j
  have hAdj (v : ContinuumPhysicalH1) : A.adjoint v=0 := by
    obtain ⟨g,hg,hgc⟩ : ∃ g : ContinuumL2, (g=ᵐ[volume] fun x=>star (J (A.adjoint v) x)) ∧
        ∀ f : ContinuumL2,continuumMatrixBilinear f g=inner ℂ (J (A.adjoint v)) f := by
      let f := J (A.adjoint v)
      have hm : MemLp (fun x=>star (f x)) 2 volume := by
        apply (Lp.memLp f).norm.mono' ((Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
        exact Eventually.of_forall fun x=>by simp
      let g := hm.toLp _
      refine ⟨g,hm.coeFn_toLp,fun k=>?_⟩
      rw [continuumMatrixBilinear_apply,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx,RCLike.inner_apply]
      rfl
    have hg0 : g=0 := by
      apply hDense
      intro i
      rw [hgc,←J.adjoint_inner_right,A.adjoint_inner_left,hA,inner_zero_right]
    apply continuumPhysicalH1Jet_injective
    rw [map_zero]
    apply Lp.ext
    filter_upwards [hg,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure R3))] with x hx hz
    rw [hg0,hz] at hx
    apply star_injective
    simpa using hx.symm
  apply ContinuousLinearMap.ext
  intro v
  change A v=0
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [←A.adjoint_inner_right v (A v),hAdj,inner_zero_right]

end MolecularGround
