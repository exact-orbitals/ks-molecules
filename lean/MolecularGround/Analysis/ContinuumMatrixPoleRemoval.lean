module
public import MolecularGround.Analysis.ContinuumMatrixPoleDensity
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuum_isUnit_of_inverse_extends
    (T A : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1) (z : ℂ)
    (hT : ContinuousAt T z) (hA : ContinuousAt A z)
    (hEq : (fun w=>Ring.inverse (T w))=ᶠ[𝓝[≠] z] A) (hUnit : ∀ᶠ w in 𝓝[≠] z,IsUnit (T w)) :
    IsUnit (T z) := by
  have hL : (fun w=>T w*A w)=ᶠ[𝓝[≠] z] (fun _=>1) := by
    filter_upwards [hEq,hUnit] with w h hu
    rw [←h]
    exact Ring.mul_inverse_cancel _ hu
  have hR : (fun w=>A w*T w)=ᶠ[𝓝[≠] z] (fun _=>1) := by
    filter_upwards [hEq,hUnit] with w h hu
    rw [←h]
    exact Ring.inverse_mul_cancel _ hu
  have hl := tendsto_nhds_unique ((hT.mul hA).tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousAt_const (y:=(1:ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1))).tendsto.mono_left nhdsWithin_le_nhds |>.congr' hL.symm)
  have hr := tendsto_nhds_unique ((hA.mul hT).tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousAt_const (y:=(1:ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1))).tendsto.mono_left nhdsWithin_le_nhds |>.congr' hR.symm)
  exact isUnit_iff_exists.2 ⟨A z,hl,hr⟩

theorem continuumMatrixPole_remove {S : Type*} (s : S→ℂ → ContinuumL2)
    (T : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1) (z : ℂ)
    (hT : ContinuousAt T z) (hM : MeromorphicAt (fun w=>Ring.inverse (T w)) z)
    (hUnit : ∀ᶠ w in 𝓝[≠] z,IsUnit (T w))
    (hs : ∀ j,ContinuousAt (s j) z)
    (hDense : ∀ u : ContinuumL2,(∀ j,continuumMatrixBilinear (s j z) u=0)→u=0)
    (hObs : ∀ i j,∃ F : ℂ→ℂ,ContinuousAt F z ∧
      ∀ᶠ w in 𝓝[≠] z,continuumMatrixResolvent (T w) (s i w) (s j w)=F w) :
    IsUnit (T z) := by
  rcases continuum_meromorphic_pole_dichotomy (fun w=>Ring.inverse (T w)) z hM with
    ⟨A,hA,hEq⟩ | ⟨n,hn,G,hG,hGne,hscale⟩
  · exact continuum_isUnit_of_inverse_extends T A z hT hA.continuousAt hEq hUnit
  · exfalso
    apply hGne
    apply continuumMatrixOperator_zero_of_dense_pairs (fun j=>s j z) hDense (G z)
    intro i j
    obtain ⟨F,hF,hObsij⟩ := hObs i j
    have hC := continuumMatrixOperator_continuousAt hG.continuousAt (hs i) (hs j)
    have hZ : ContinuousAt (fun w : ℂ=>(w-z)^n*F w) z := ((continuousAt_id.sub continuousAt_const).pow n).mul hF
    have hEq : (fun w=>continuumMatrixOperator (G w) (s i w) (s j w))=ᶠ[𝓝[≠] z] (fun w=>(w-z)^n*F w) := by
      filter_upwards [hscale,hObsij] with w hw ho
      rw [hw,continuumMatrixOperator_smul]
      change (w-z)^n*continuumMatrixResolvent (T w) (s i w) (s j w)=(w-z)^n*F w
      rw [ho]
    have h := tendsto_nhds_unique (hC.tendsto.mono_left nhdsWithin_le_nhds)
      ((hZ.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm)
    change continuumMatrixOperator (G z) (s i z) (s j z)=(z-z)^n*F z at h
    simpa [Nat.ne_of_gt hn] using h

end MolecularGround
