module

public import MolecularGround.Fractional.TrimerNeutralHighGraph
public import MolecularGround.Fractional.TrimerNeutralPhysicalLine

/-! Configuration graph error to the actual selected fixed-spin line. -/

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)

/-- The physical configuration graph error from a scalar trial with the
fixed-spin mirror and electron-permutation symmetries. -/
theorem residual_physical_line_graph (hD : 384 * G.R ≤ D) (hRadial : G.Radial)
    (P : G.BlockLabels g H hD) {s : State g.molecule 3} (hs : g.IsNeutralMember s)
    {E δ : ℝ} (hδ : 0 < δ) (hGap : δ ≤ G.level - E) (hE : |E| ≤ 2)
    {u l : Config 3 → ℂ} {du : Fin 3 × Fin 3 → Config 3 → ℂ}
    (hu : HasH2Laplacian u du l) {U R : HeatSpace}
    (hU : U =ᵐ[volume] u) (hR : R =ᵐ[volume] g.molecule.shifted E u l)
    (hm : (Motion.mirror g).pull U = U)
    (hp : (Motion.electrons g.molecule Central.swap).pull U = -U) :
    ∃ (a : ℂ) (W : HeatSpace) (dw : Fin 3 × Fin 3 → Config 3 → ℂ)
      (lw : Config 3 → ℂ),
      U = a • physicalEvenComponent s + W ∧ W ∈ (G.block g H)ᗮ ∧
      HasH2Laplacian W dw lw ∧
      ‖W‖ + (eLpNorm lw 2 volume).toReal ≤ (20001 / δ + 20000) * ‖R‖ := by
  let K := G.block g H
  have : FiniteDimensional ℂ K := G.block_finite g H hD
  obtain ⟨V,hV,hVn,hVs⟩ := G.physicalEvenComponent_line_of_labels g H hD P hs
  obtain ⟨W,dw,lw,hW,hL,hw,hBound⟩ := G.residual_high_graph g H hD hδ hGap hE hu hU hR
  let x : K := ⟨U - W, hL⟩
  have hProj : K.starProjection U = U - W :=
    Submodule.eq_starProjection_of_mem_orthogonal' hL hW (by abel)
  have hProj' : (⟨K.starProjection U,K.starProjection_apply_mem U⟩ : K) = x :=
    Subtype.ext hProj
  have hxs : MirrorEvenOdd g G H x := hProj' ▸ G.starProjection_mirrorEvenOdd g H hD hm hp
  obtain ⟨a,ha⟩ := G.mirrorEvenOdd_same_line g H hD hRadial hxs hVs hVn
  refine ⟨a,W,dw,lw,?_ ,hW,hw,hBound⟩
  have he : U - W = a • (V : HeatSpace) := congrArg Subtype.val ha
  rw [hV] at he
  exact sub_eq_iff_eq_add.mp he

end MolecularGround.Fractional.Trimer.LocalizedGap
