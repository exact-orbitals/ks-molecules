module
public import MolecularGround.Analysis.ContinuumThresholdBaseNorm
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumThresholdBaseMass_smul (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (e : ℝ) (v : H) (c : ℂ) :
    continuumWeightedMassDensity J (fun _=>0) e (c • v)=ᵐ[volume]
      fun x=>‖c‖^2*continuumWeightedMassDensity J (fun _=>0) e v x := by
  filter_upwards [Lp.coeFn_smul c (J none v)] with x hx
  unfold continuumWeightedMassDensity
  simp only [Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [map_smul,hx,Pi.smul_apply,norm_smul,mul_pow]
  ring

theorem continuumThresholdBaseNorm_smul
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i=>J (some i) u))
    (e : ℝ) (he : 0≤e) (v : H) (c : ℂ)
    (hMI : Integrable (continuumWeightedMassDensity J (fun _=>0) e v)) :
    Integrable (continuumWeightedMassDensity J (fun _=>0) e (c • v)) ∧
    continuumWeightedXNorm J (fun _=>0) e (c • v)=‖c‖*continuumWeightedXNorm J (fun _=>0) e v := by
  have hM := continuumThresholdBaseMass_smul J e v c
  have hMI' := (hMI.const_mul (‖c‖^2)).congr hM.symm
  refine ⟨hMI',?_⟩
  have h := (continuumThresholdBaseNorm_components J hG e he v hMI).2
  have h' := (continuumThresholdBaseNorm_components J hG e he (c • v) hMI').2
  have hRad : (∫ x,‖J none (c • v) x‖^2/‖x‖)=‖c‖^2*(∫ x,‖J none v x‖^2/‖x‖) := by
    rw [map_smul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (J none v)] with x hx
    rw [hx,Pi.smul_apply,norm_smul,mul_pow]
    ring
  have hSq : continuumWeightedXNorm J (fun _=>0) e (c • v)^2=
      (‖c‖*continuumWeightedXNorm J (fun _=>0) e v)^2 := by
    rw [h',mul_pow,h,hRad]
    simp only [map_smul,norm_smul,mul_pow,←Finset.mul_sum]
    ring
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hSq |>.elim id (fun hEq=>by
    have h1 : 0≤continuumWeightedXNorm J (fun _=>0) e (c • v) := Real.sqrt_nonneg _
    have h2 : 0≤‖c‖*continuumWeightedXNorm J (fun _=>0) e v := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    linarith)

end MolecularGround
