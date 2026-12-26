module
public import MolecularGround.Analysis.ContinuumAnnulusGeometry
public import MolecularGround.Analysis.ContinuumPlateauBallData
public import MolecularGround.Analysis.ContinuumPlateauBallNorm
open MeasureTheory Set Filter Metric
open scoped ContDiff Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

structure ContinuumAnnulusTrace (mol : Molecule) (α : ℝ) (E : ℂ) (Ω : Set R3) (M : ℝ) where
  value : R3→ℂ
  smooth : ContDiffOn ℝ ∞ value Ω
  weak : HasWeakLaplacianIn Ω value (fun x=>mol.continuumPlateauRealCoefficient α E x*value x)
  bound : ∀ x∈Ω, ‖value x‖≤M

/-- A bounded smooth trace has finite local L² norm on any ball contained
in its region, regardless of its values elsewhere. -/
theorem ContinuumAnnulusTrace.memLp_ball {mol : Molecule} {α : ℝ} {E : ℂ} {Ω : Set R3} {M : ℝ}
    (hΩ : IsOpen Ω) (u : ContinuumAnnulusTrace mol α E Ω M) (y : R3) (s : ℝ)
    (hsub : ball y s⊆Ω) : MemLp u.value 2 (volume.restrict (ball y s)) := by
  letI : IsFiniteMeasure (volume.restrict (ball y s)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  exact MemLp.of_bound ((u.smooth.continuousOn.mono hsub).aestronglyMeasurable measurableSet_ball) M
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx;exact u.bound x (hsub hx))

end MolecularGround
