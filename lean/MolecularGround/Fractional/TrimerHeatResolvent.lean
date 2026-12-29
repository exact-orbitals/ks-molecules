module

public import MolecularGround.Fractional.CoulombSpatialInverse

/-! The scalar three-electron Coulomb resolvent used by the heat evolution. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

/-- A positive bounded inverse with its strong equation on the scalar
configuration space. No electron statistics enter this construction. -/
structure HeatResolvent (mol : Molecule) where
  c : ℝ
  cpos : 0 < c
  B : HeatSpace →L[ℂ] HeatSpace
  positive : B.IsPositive
  norm_le : ‖B‖ ≤ 2 / c
  solves : ∀ f : HeatSpace, ∃ g l, HasH2Laplacian (B f) g l ∧
    ∀ x, mol.shifted (-c) (B f) l x = f x

theorem exists_heatResolvent (mol : Molecule) : Nonempty (HeatResolvent mol) := by
  obtain ⟨C,hC,h⟩ := exists_coulomb_bound mol 3
  have hV (f : Config 3 → ℂ) (g : Fin 3 × Fin 3 → Config 3 → ℂ) (hg : HasH1Gradient f g) :
      MemLp (fun y => spatialAttraction mol y • f y) 2 volume ∧
      (∫ y, ‖spatialAttraction mol y • f y‖ ^ 2) ≤ C * ∑ i, ∫ y, ‖g i y‖ ^ 2 := by
    simp only [spatialAttraction, neg_smul, norm_neg]
    exact ⟨(hg.memLp_coulombEnergy_smul (mol := mol)).neg, h _ _ hg⟩
  obtain ⟨B,hB,hn,hf⟩ := exists_spatialOperator ℂ hC hV le_rfl
  refine ⟨⟨1+2*C, by positivity, B, hB, hn, fun f => ?_⟩⟩
  obtain ⟨g,hg⟩ := hf f
  refine ⟨g, _, hg.hasH2Laplacian (Lp.memLp f), fun x => ?_⟩
  simp only [Molecule.shifted, spatialAttraction]
  module

theorem HeatResolvent.injective (H : HeatResolvent mol) : Function.Injective H.B := by
  intro f g he
  let x := f - g
  have hx : H.B x = 0 := by unfold x; rw [map_sub, he, sub_self]
  obtain ⟨G,l,hl,hs⟩ := H.solves x
  have h0 : H.B x =ᵐ[volume] (fun _ => (0:ℂ)) := by
    rw [hx]
    exact Lp.coeFn_zero _ _ _
  have hzero : l =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hl.memLp_laplacian.locallyIntegrable one_le_two) fun η hη hc => ?_
    rw [← hl.weak _ ⟨hη,hc⟩, ← integral_zero (Config 3) ℂ]
    apply integral_congr_ae
    filter_upwards [h0] with y hy
    simp [hy]
  apply sub_eq_zero.mp
  change x = 0
  apply Lp.ext
  filter_upwards [h0, hzero, Lp.coeFn_zero ℂ 2 (volume : Measure (Config 3))] with y hy hz _
  rw [← hs y]
  simp [Molecule.shifted,hy,hz]

end MolecularGround.Fractional.Trimer
