module

public import MolecularGround.Fractional.TrimerNeutralResidualProjection
public import MolecularGround.Fractional.TrimerNeutralUniformGraph

/-! Uniform graph approximation by the exact spatial low block. -/

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)

/-- A positive lower bound on the energy separation turns the full trial
residual into a configuration graph norm bound for the high component. -/
theorem residual_high_graph (hD : 384 * G.R ≤ D)
    {E δ : ℝ} (hδ : 0 < δ) (hGap : δ ≤ G.level - E) (hE : |E| ≤ 2)
    {u l : Config 3 → ℂ} {du : Fin 3 × Fin 3 → Config 3 → ℂ}
    (hu : HasH2Laplacian u du l) {U R : HeatSpace}
    (hU : U =ᵐ[volume] u) (hR : R =ᵐ[volume] g.molecule.shifted E u l) :
    ∃ (W : HeatSpace) (dw : Fin 3 × Fin 3 → Config 3 → ℂ) (lw : Config 3 → ℂ),
      W ∈ (G.block g H)ᗮ ∧ U - W ∈ G.block g H ∧ HasH2Laplacian W dw lw ∧
      ‖W‖ + (eLpNorm lw 2 volume).toReal ≤ (20001 / δ + 20000) * ‖R‖ := by
  obtain ⟨W,dw,lw,highR,hW,hP,_,_,hw,hShift,hRnorm,hGapNorm⟩ :=
    G.residual_high g H hD (by linarith only [hδ,hGap]) hu hU hR
  refine ⟨W,dw,lw,hW,hP,hw,?_⟩
  have hProd := (mul_le_mul_of_nonneg_right hGap (norm_nonneg W)).trans hGapNorm
  have hWnorm : ‖W‖ ≤ ‖R‖ / δ := (le_div_iff₀ hδ).2 (by simpa only [mul_comm] using hProd)
  have h := EquilateralTrimer.uniform_laplacian_graph g hE hw
  rw [eLpNorm_congr_ae hShift, ← Lp.norm_def, ← Lp.norm_def] at h
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add hWnorm hRnorm) (by norm_num : (0 : ℝ) ≤ 20000)
  calc
    _ ≤ ‖R‖ / δ + 20000 * (‖R‖ / δ + ‖R‖) := add_le_add hWnorm (h.trans hh)
    _ = _ := by ring

end MolecularGround.Fractional.Trimer.LocalizedGap
