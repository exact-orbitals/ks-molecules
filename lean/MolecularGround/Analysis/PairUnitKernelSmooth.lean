module
public import MolecularGround.Analysis.PairUnitRecurrence
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

lemma normalizedCrossCoeff_analyticAt {m : ℕ} (X : Config m) (U : Config 1)
    (hx : X≠0) (hu : U≠0) (h : ∀ ν,pos (pairUnit X) ν≠0) (n : ℕ) :
    AnalyticAt ℝ (fun a : Config m×Config 1=>normalizedCrossCoeff a.1 a.2 n) (X,U) := by
  let L := pairAngleEmbed m
  let V := pairCrossNormalizedDomain m
  have hV : IsOpen V := pairCrossNormalizedDomain_open m
  have hxV : L (X,U)∈V := by
    refine ⟨hx,hu,?_⟩
    intro ν
    simpa [L,pairAngleEmbed_apply] using h ν
  let g := radialTaylorCoeff ((0,0),1) (@pairCrossNormalizedJoint m) n
  have ha : AnalyticAt ℝ (fun a=>g (L a)) (X,U) :=
    AnalyticAt.comp (f:=L) (g:=g) (radialTaylorCoeff_analyticAt hV
      (fun y hy=>pairCrossNormalizedJoint_analyticAt hy) hxV _ n) (L.analyticAt _)
  apply ha.congr
  filter_upwards [(hV.preimage L.continuous).mem_nhds hxV] with a ha
  have ha' : L a∈V := ha
  have hpos (ν : Fin m) : pos (pairUnit a.1) ν≠0 := by
    have hh := ha'.2.2 ν
    simpa [L,pairAngleEmbed_apply] using hh
  exact (normalizedCrossCoeff_radialTaylorCoeff a.1 a.2 hpos n).symm

end MolecularGround
