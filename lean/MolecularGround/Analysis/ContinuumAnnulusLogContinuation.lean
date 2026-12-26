module
public import MolecularGround.Analysis.ContinuumAnnulusInitial
public import MolecularGround.Analysis.ContinuumLogStripGlue
open Set Filter MeasureTheory Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumLogSector (a b β : ℝ) : Set ℂ :=
  {z | a<z.re ∧ z.re<b ∧ min 0 β ≤ z.im ∧ z.im ≤ max 0 β}

end MolecularGround
