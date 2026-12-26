module

public import MolecularGround.Analysis.ContinuumWeightedSource

open MeasureTheory Filter Set
open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem continuumWeightedSourceLeft_norm_bound
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ : ℝ→ℝ) (Eabs : ℝ) (hE : 0≤Eabs) (v : H)
    (hF : MemLp (continuumWeightedSourceLeft J μ v) 2 volume)
    (hM : Integrable (continuumWeightedMassDensity J μ Eabs v)) :
    ‖hF.toLp _‖^2≤∫ x,continuumWeightedMassDensity J μ Eabs v x := by
  rw [Lp.norm_toLp,toReal_eLpNorm_sq hF]
  apply integral_mono_ae (hF.integrable_norm_pow two_ne_zero) hM
  filter_upwards [] with x
  have hV : 0≤Real.exp (μ ‖x‖)*‖J none v x‖ := by positivity
  unfold continuumWeightedSourceLeft continuumWeightedMassDensity
  dsimp only
  rw [Real.norm_of_nonneg (by positivity : 0≤(Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖J none v x‖),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),mul_pow,mul_pow,inv_pow,Real.sq_sqrt (norm_nonneg x)]
  have hp : 0≤Eabs*(Real.exp (μ ‖x‖)*‖J none v x‖)^2 := by positivity
  linarith only [hp,show (‖x‖)⁻¹*(Real.exp (μ ‖x‖))^2*‖J none v x‖^2=
    (Real.exp (μ ‖x‖)*‖J none v x‖)^2/‖x‖ by ring]

end MolecularGround
