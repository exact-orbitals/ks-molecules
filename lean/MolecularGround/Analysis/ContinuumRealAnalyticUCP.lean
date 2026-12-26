module

public import MolecularGround.Analysis.ContinuumPhysicalLocalCoulomb
public import MolecularGround.Analysis.QuantitativeAnalyticRegularity
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Uniqueness

open Filter Set Metric
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Real analytic continuation on the connected complement of finitely
many nuclear positions suffices for physical exterior unique continuation. -/
theorem continuumRealAnalyticUCP (mol : Molecule) (u : R3 → ℂ) (hu : Continuous u)
    (ha : AnalyticOnNhd ℝ u (range mol.position)ᶜ) (z : R3) (hz : z∉range mol.position)
    (hzero : u=ᶠ[𝓝 z] fun _ => 0) : u=0 := by
  have hs : (range mol.position).Countable := (Set.finite_range _).countable
  have hRank : 1<Module.rank ℝ R3 := by
    rw [←Module.finrank_eq_rank]
    simp [R3]
  have hConn := hs.isConnected_compl_of_one_lt_rank hRank
  have hEq := ha.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=(0:ℂ))) hConn.isPreconnected hz hzero
  have hd : Dense (range mol.position)ᶜ := hs.dense_compl ℝ
  have hclosed : IsClosed {x : R3 | u x=0} := isClosed_eq hu continuous_const
  have hsub : (range mol.position)ᶜ⊆{x : R3 | u x=0} := hEq
  have hcl := closure_minimal hsub hclosed
  rw [hd.closure_eq] at hcl
  funext x
  exact hcl (mem_univ x)

end MolecularGround
