module
public import MolecularGround.Analysis.ContinuumRadialFluxPhysical
public import MolecularGround.Analysis.ContinuumSpherePairCauchy
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRadialFluxSigns (u : R3 → ℂ) (V : R3 → ℝ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (r : ℝ)
    (hSphere : ∀ dir : ContinuumSphere,r • (dir:R3)∈U)
    (hV : ∀ dir : ContinuumSphere,V (r • (dir:R3)) ≤ 0) :
    let w := continuumPhysicalRadialFluxData u V
    0≤w.A r ∧ 0≤w.B r ∧ 0≤w.C r ∧ w.P r≤0 ∧
    ∀ m : ℝ,0≤w.Bm m r ∧
      |w.D r+m*w.A r/r|≤Real.sqrt (w.A r)*Real.sqrt (w.Bm m r) := by
  intro w
  let W := continuumEigenRadialValue u r
  let Y := continuumEigenRadialFirst u r
  have hc : Continuous (fun dir : ContinuumSphere=>r • (dir:R3)) :=
    (continuous_const (y:=r)).smul continuous_subtype_val
  have huw : Continuous (fun dir : ContinuumSphere=>u (r • (dir:R3))) := by
    rw [←continuousOn_univ]
    exact hu.continuousOn.comp hc.continuousOn (fun dir _=>hSphere dir)
  have hw : Continuous W := huw.const_smul r
  have hy : Continuous Y := by
    have he : Y = fun dir : ContinuumSphere=>continuumRadialFluxFirstField u (r • (dir:R3)) :=
      funext fun dir=>continuumRadialFluxFirstField_eq u U hU hu r dir (hSphere dir)
    rw [he,←continuousOn_univ]
    exact (continuumRadialFluxFirstField_smooth u U hU hu).continuousOn.comp
      hc.continuousOn (fun dir _=>hSphere dir)
  have hA : 0≤w.A r := continuumSpherePair_self_nonneg W
  have hB : 0≤w.B r := continuumSpherePair_self_nonneg Y
  have hC : 0≤w.C r := by
    unfold w continuumPhysicalRadialFluxData
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>continuumSpherePair_self_nonneg _
  have hP : w.P r≤0 := by
    unfold w continuumPhysicalRadialFluxData continuumSpherePair
    apply integral_nonpos
    intro dir
    change inner ℝ (W dir) (V (r • (dir:R3)) • W dir) ≤ 0

    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonpos_of_nonneg (hV dir) real_inner_self_nonneg
  refine ⟨hA,hB,hC,hP,fun m=>?_⟩
  let Z := fun dir : ContinuumSphere=>Y dir+(m/r:ℝ) • W dir
  have hz : Continuous Z := hy.add (hw.const_smul (m/r))
  have hBm : continuumSpherePair Z Z=w.Bm m r := by
    unfold Z
    rw [continuumSpherePair_quadratic Y W hy hw (m/r),continuumSpherePair_symm Y W]
    change w.B r + 2*(m/r)*w.D r+(m/r)^2*w.A r=w.Bm m r
    unfold ContinuumRadialFluxData.Bm
    ring
  have hDZ : continuumSpherePair W Z=w.D r+m*w.A r/r := by
    unfold Z
    rw [continuumSpherePair_add_right W Y (fun dir=>(m/r:ℝ) • W dir) hw hy (hw.const_smul (m/r:ℝ)),
        continuumSpherePair_smul_right]
    change w.D r+(m/r)*w.A r=_
    ring
  refine ⟨?_,?_⟩
  · rw [←hBm];exact continuumSpherePair_self_nonneg Z
  · rw [←hDZ,←hBm]
    exact continuumSpherePair_cauchy W Z hw hz

end MolecularGround
