module

public import MolecularGround.Fractional.TrimerNeutralLineGraph
public import MolecularGround.Fractional.TrimerNeutralLinePhase

/-! Sign-normalization propagates through the configuration Laplacian. -/

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

private theorem eq_laplacian_of_ae {u v l m : Config 3 → ℂ}
    {du dv : Fin 3 × Fin 3 → Config 3 → ℂ}
    (hu : HasH2Laplacian u du l) (hv : HasH2Laplacian v dv m)
    (he : u =ᵐ[volume] v) : l =ᵐ[volume] m := by
  have h := hu.sub hv
  have h0 : (fun x => l x - m x) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h.memLp_laplacian.locallyIntegrable one_le_two)
    intro η hη hSupp
    rw [← h.weak _ ⟨hη,hSupp⟩, ← integral_zero (Config 3) ℂ]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change _ • (u x - v x) = 0
    rw [hx,sub_self,smul_zero]
  exact h0.mono fun _ hx => sub_eq_zero.mp hx

/-- The coefficient correction from the high-block graph approximation
can be paid using the actual normalized eigenstate graph norm. -/
theorem line_graph_sign {u v lu lv lw : Config 3 → ℂ}
    {du dv dw : Fin 3 × Fin 3 → Config 3 → ℂ} {U V W : HeatSpace} {a : ℂ}
    (hu : HasH2Laplacian u du lu) (hv : HasH2Laplacian v dv lv) (hw : HasH2Laplacian W dw lw)
    (hU : U =ᵐ[volume] u) (hV : V =ᵐ[volume] v)
    (hUr : ∀ᵐ x, (U x).im = 0) (hVr : ∀ᵐ x, (V x).im = 0)
    (hV₀ : V ≠ 0) (hMass : ‖U‖ = ‖V‖)
    (hUV : U = a • V + W) (hOrth : ⟪V,W⟫_ℂ = 0)
    {C : ℝ} (hC : 0 ≤ C) (hGraph : (eLpNorm lv 2 volume).toReal ≤ C * ‖V‖) :
    ∃ b : ℝ, (b = 1 ∨ b = -1) ∧
      ‖U - (b : ℂ) • V‖ + (eLpNorm (lu - fun x => b • lv x) 2 volume).toReal ≤
        (2 + C) * (‖W‖ + (eLpNorm lw 2 volume).toReal) := by
  obtain ⟨b,hb,hPhase,hMassErr⟩ := real_line_sign hUr hVr hV₀ hMass hUV hOrth
  have hVa : HasH2Laplacian (fun x => a • v x) (fun i x => a • dv i x) (fun x => a • lv x) :=
    hv.clm (complexMult a)
  have hA : HasH2Laplacian (fun x => u x - a • v x)
      (fun i x => du i x - a • dv i x) (fun x => lu x - a • lv x) :=
    hu.sub hVa
  have hWa : W =ᵐ[volume] fun x => u x - a • v x := by
    have he : W = U - a • V := by rw [hUV]; abel
    rw [he]
    filter_upwards [Lp.coeFn_sub U (a • V),Lp.coeFn_smul a V,hU,hV] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄]
  have hLap := eq_laplacian_of_ae hw hA hWa
  have hDecomp : (lu - fun x => b • lv x) =ᵐ[volume] lw + (a - (b : ℂ)) • lv := by
    filter_upwards [hLap] with x hx
    change lw x = lu x - a • lv x at hx
    change lu x - b • lv x = lw x + (a - (b : ℂ)) • lv x
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),hx,sub_smul]
    abel
  have hL := eLpNorm_add_le (μ := volume) (f := lw) (g := (a - (b : ℂ)) • lv)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hLp := hv.memLp_laplacian.const_smul (a - (b : ℂ))
  have hFin := ENNReal.add_ne_top.mpr ⟨hw.memLp_laplacian.eLpNorm_ne_top,hLp.eLpNorm_ne_top⟩
  have hBound := ENNReal.toReal_mono hFin hL
  rw [← eLpNorm_congr_ae hDecomp, ENNReal.toReal_add hw.memLp_laplacian.eLpNorm_ne_top
    hLp.eLpNorm_ne_top, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm] at hBound
  have hCorr : ‖a - (b : ℂ)‖ * (eLpNorm lv 2 volume).toReal ≤ C * ‖W‖ := by
    calc
      _ ≤ ‖a - (b : ℂ)‖ * (C * ‖V‖) := mul_le_mul_of_nonneg_left hGraph (norm_nonneg _)
      _ = C * (‖a - (b : ℂ)‖ * ‖V‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPhase hC
  refine ⟨b,hb,?_⟩
  have hLast := mul_le_mul_of_nonneg_right (show 1 ≤ 2 + C by linarith only [hC])
    (ENNReal.toReal_nonneg (a := eLpNorm lw 2 volume))
  nlinarith only [hBound,hCorr,hMassErr,hLast]

end MolecularGround.Fractional.Trimer
