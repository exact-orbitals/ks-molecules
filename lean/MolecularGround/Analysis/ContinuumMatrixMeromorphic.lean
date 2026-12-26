module
public import MolecularGround.Analysis.ContinuumMatrixPathIdentity
public import MolecularGround.Analysis.ContinuumFredholmPole
public import MolecularGround.Analysis.ContinuumMeromorphicIdentity
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumMatrixOperator (A : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1) (f g : ContinuumL2) : ℂ :=
  continuumMatrixBilinear g (continuumPhysicalH1Jet none (A ((continuumPhysicalH1Jet none).adjoint f)))

theorem continuumMatrixOperator_smul (c : ℂ) (A : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (f g : ContinuumL2) : continuumMatrixOperator (c • A) f g=c*continuumMatrixOperator A f g := by
  unfold continuumMatrixOperator
  rw [smul_apply,map_smul,map_smul]
  rfl

theorem continuumMatrixOperator_analyticAt {A : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1}
    {f g : ℂ → ContinuumL2} {z : ℂ} (hA : AnalyticAt ℂ A z) (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun w=>continuumMatrixOperator (A w) (f w) (g w)) z := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.1
    (hA.eventually_analyticAt.and (hf.eventually_analyticAt.and hg.eventually_analyticAt))
  apply (DifferentiableOn.analyticOnNhd (s:=ball z r) _ isOpen_ball) z (mem_ball_self hr)
  intro w hw
  obtain ⟨hA',hf',hg'⟩ := hball hw
  have hsrc := ((continuumPhysicalH1Jet none).adjoint.differentiableAt).comp w hf'.differentiableAt
  have hsol := hA'.differentiableAt.clm_apply hsrc
  have hj := (continuumPhysicalH1Jet none).differentiableAt.comp w hsol
  have hleft := continuumMatrixBilinear.differentiableAt.comp w hg'.differentiableAt
  exact (hleft.clm_apply hj).differentiableWithinAt

theorem continuumMatrixOperator_continuousAt {A : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1}
    {f g : ℂ → ContinuumL2} {z : ℂ} (hA : ContinuousAt A z) (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun w=>continuumMatrixOperator (A w) (f w) (g w)) z := by
  unfold continuumMatrixOperator
  have hsrc := (continuumPhysicalH1Jet none).adjoint.continuous.continuousAt.comp hf
  have hsol := hA.clm_apply hsrc
  have hj := (continuumPhysicalH1Jet none).continuous.continuousAt.comp hsol
  exact (continuumMatrixBilinear.continuous.continuousAt.comp hg).clm_apply hj

theorem continuumMatrixOperator_meromorphicAt
    {A : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1}
    {f g : ℂ → ContinuumL2} {z : ℂ} (hA : MeromorphicAt A z) (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) : MeromorphicAt (fun w=>continuumMatrixOperator (A w) (f w) (g w)) z := by
  obtain ⟨k,B,hB,hEq⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.1 hA
  apply MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.2
  refine ⟨k,fun w=>continuumMatrixOperator (B w) (f w) (g w),
    continuumMatrixOperator_analyticAt hB hf hg,?_⟩
  filter_upwards [hEq] with w hw
  rw [hw,continuumMatrixOperator_smul,smul_eq_mul]

theorem continuumMatrixResolvent_meromorphicAt
    {A : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1}
    {f g : ℂ → ContinuumL2} {z : ℂ} (hA : MeromorphicAt (fun w=>Ring.inverse (A w)) z)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    MeromorphicAt (fun w=>continuumMatrixResolvent (A w) (f w) (g w)) z :=
  continuumMatrixOperator_meromorphicAt hA hf hg

end MolecularGround
