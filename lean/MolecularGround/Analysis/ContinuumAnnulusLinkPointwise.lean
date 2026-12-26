module
public import MolecularGround.Analysis.ContinuumAnnulusIteration
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem ContinuumAnnulusLink.agreement_center {Ω U : Set R3} {s : R3 → ℝ} {c δ B : ℝ}
    {u v : R3 → ℂ} {G : ContinuumComplexR3 → ℂ} (h : ContinuumAnnulusLink Ω s c δ B u v G)
    (hu : ContinuousOn u U) (y : R3) (hy : y∈Ω) (hr : 0<c*s y)
    (hsub : ball y (c*s y)⊆U) : u y=G (realEmbed y) := by
  let V := ball y (c*s y)
  have hG : ContinuousOn (fun x=>G (realEmbed x)) V := by
    apply h.analytic.continuousOn.comp realEmbed.continuous.continuousOn
    intro x hx
    exact mem_iUnion.2 ⟨⟨y,hy⟩,realEmbed_ball hx⟩
  have hEq : EqOn u (fun x=>G (realEmbed x)) V := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=V) _ isOpen_ball (hu.mono hsub) hG
    exact (ae_restrict_iff' measurableSet_ball).2 (h.agreement y hy)
  exact hEq (mem_ball_self hr)

end MolecularGround
