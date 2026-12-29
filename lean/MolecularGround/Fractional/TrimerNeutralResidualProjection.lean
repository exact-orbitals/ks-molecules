module

public import MolecularGround.Fractional.TrimerSixModes

/-! Projection of a scalar three-electron graph residual onto the exact high block. -/

open Filter MeasureTheory
open scoped InnerProductSpace ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)

/-- The complementary projection commutes with the physical resolvent. -/
private theorem highProjection_resolvent [ (G.block g H).HasOrthogonalProjection ]
    (z : HeatSpace) :
    (G.block g H)ᗮ.starProjection (H.B z) = H.B ((G.block g H)ᗮ.starProjection z) := by
  let K := G.block g H
  let p := K.starProjection z
  let q := Kᗮ.starProjection z
  have hp : p ∈ K := K.starProjection_apply_mem z
  have hq : q ∈ Kᗮ := Kᗮ.starProjection_apply_mem z
  have hqB : H.B q ∈ Kᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    intro u hu
    exact (H.positive.isSymmetric u q).symm.trans (hq _ (G.block_invariant g H u hu))
  have hz : z = q + p := by
    change z = Kᗮ.starProjection z + K.starProjection z
    rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
  apply Submodule.eq_starProjection_of_mem_orthogonal' hqB
    ((Submodule.le_orthogonal_orthogonal K) (G.block_invariant g H p hp))
  conv_lhs => rw [hz, map_add]

private theorem shifted_change (E c : ℝ) (u l : Config 3 → ℂ) (x : Config 3) :
    g.molecule.shifted (-c) u l x = g.molecule.shifted E u l x + (E + c) • u x := by
  simp only [Molecule.shifted]
  module

/-- The exact scalar three-electron high component has an (H^2) equation
whose residual is the orthogonal high projection of the original residual.
Its norm is at most the residual divided by the energy gap. -/
theorem residual_high (hD : 384 * G.R ≤ D)
    {E : ℝ} (_hGap : E < G.level)
    {u l : Config 3 → ℂ} {du : Fin 3 × Fin 3 → Config 3 → ℂ}
    (hu : HasH2Laplacian u du l) {U R : HeatSpace}
    (hU : U =ᵐ[volume] u) (hR : R =ᵐ[volume] g.molecule.shifted E u l) :
    ∃ (W : HeatSpace) (dw : Fin 3 × Fin 3 → Config 3 → ℂ) (lw : Config 3 → ℂ)
      (Rhi : HeatSpace),
      W ∈ (G.block g H)ᗮ ∧ U - W ∈ G.block g H ∧
      Rhi ∈ (G.block g H)ᗮ ∧ R - Rhi ∈ G.block g H ∧
      HasH2Laplacian W dw lw ∧
      g.molecule.shifted E W lw =ᵐ[volume] Rhi ∧
      ‖Rhi‖ ≤ ‖R‖ ∧ (G.level - E) * ‖W‖ ≤ ‖R‖ := by
  let K := G.block g H
  have : FiniteDimensional ℂ K := G.block_finite g H hD
  let Q := Kᗮ.starProjection
  let W := Q U
  let Rhi := Q R
  let T := R + ((E + H.c : ℝ) : ℂ) • U
  let X := Q T
  have hTE : T =ᵐ[volume] g.molecule.shifted (-H.c) u l := by
    filter_upwards [Lp.coeFn_add R (((E + H.c : ℝ) : ℂ) • U),
      Lp.coeFn_smul ((E + H.c : ℝ) : ℂ) U, hR, hU] with x h₁ h₂ h₃ h₄
    rw [show T x = (R + ((E + H.c : ℝ) : ℂ) • U) x from rfl,
      h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, shifted_change g E H.c u l x,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hBU : H.B T = U := H.inverse hU hu hTE
  have hBX : H.B X = W := (highProjection_resolvent g G H T).symm.trans (congrArg Q hBU)
  have hX : X = Rhi + ((E + H.c : ℝ) : ℂ) • W := by
    simp only [X, T, Rhi, W, map_add, map_smul]
  obtain ⟨dw,lw,hW,hwE⟩ := H.solves X
  rw [hBX] at hW hwE
  have hWRes : g.molecule.shifted E W lw =ᵐ[volume] Rhi := by
    have hX' : X =ᵐ[volume] fun x => Rhi x + (E + H.c) • W x := by
      rw [hX]
      filter_upwards [Lp.coeFn_add Rhi (((E + H.c : ℝ) : ℂ) • W),
        Lp.coeFn_smul ((E + H.c : ℝ) : ℂ) W] with x h₁ h₂
      rw [h₁, Pi.add_apply, h₂, Pi.smul_apply]
      rfl
    filter_upwards [hX'] with x hx
    have hh := (hwE x).trans hx
    rw [shifted_change g E H.c] at hh
    exact add_right_cancel hh
  have hWmem : W ∈ Kᗮ := Kᗮ.starProjection_apply_mem U
  have hRmem : Rhi ∈ Kᗮ := Kᗮ.starProjection_apply_mem R
  have hLow (z : HeatSpace) : z - Q z ∈ K := by
    change z - Kᗮ.starProjection z ∈ K
    rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    exact K.starProjection_apply_mem z
  have hNR : ‖Rhi‖ ≤ ‖R‖ := Kᗮ.norm_starProjection_apply_le R
  refine ⟨W,dw,lw,Rhi,hWmem,hLow U,hRmem,hLow R,hW,hWRes,hNR,?_⟩
  have hPair : (⟪X,W⟫_ℂ).re = (⟪Rhi,W⟫_ℂ).re + (E + H.c) * ‖W‖ ^ 2 := by
    have hn : (⟪W,W⟫_ℂ).re = ‖W‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) W
    rw [hX, inner_add_left, Complex.add_re, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul]
    exact congrArg (fun x : ℝ => (⟪Rhi,W⟫_ℂ).re + (E + H.c) * x) hn
  have hF := G.off_block g H (Kᗮ.starProjection_apply_mem T)
  change (H.c + G.level) * ‖H.B X‖ ^ 2 ≤ (⟪X,H.B X⟫_ℂ).re at hF
  rw [hBX,hPair] at hF
  have hc : (G.level - E) * ‖W‖ ^ 2 ≤ (⟪Rhi,W⟫_ℂ).re := by nlinarith only [hF]
  by_cases hw : ‖W‖ = 0
  · rw [hw,mul_zero]
    exact norm_nonneg _
  apply (mul_le_mul_iff_right₀ ((norm_nonneg _).lt_of_ne' hw)).mp
  calc
    _ = (G.level - E) * ‖W‖ ^ 2 := by ring
    _ ≤ (⟪Rhi,W⟫_ℂ).re := hc
    _ ≤ ‖Rhi‖ * ‖W‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hNR (norm_nonneg _)).trans_eq (mul_comm _ _)

end MolecularGround.Fractional.Trimer.LocalizedGap
