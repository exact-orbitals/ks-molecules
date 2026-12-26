module

public import MolecularGround.Analysis.ContinuumTruncatedWeightDensities
public import MolecularGround.Analysis.ContinuumTruncatedSource
public import MolecularGround.Analysis.ContinuumBoundedWeightEstimate

open MeasureTheory Filter Set
open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Fatou passage from uniformly bounded smooth logarithmic truncations to
the full unbounded weight, retaining the exact source X estimate. -/
theorem continuumUnboundedWeightEstimate
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ : ℝ→ℝ) (hm : ContDiff ℝ ∞ μ) (hμ : ∀ t,0≤μ t) (Eabs : ℝ) (hE : 0≤Eabs)
    (v : H) (s : R3→ℂ) (L C : ℝ) (hC : 0≤C)
    (hS : MemLp (continuumWeightedSourceRight μ s) 2 volume)
    (hKI : ∀ n, Integrable (continuumWeightedKineticDensity J (continuumTruncatedLogWeight μ n) v))
    (hMI : ∀ n, Integrable (continuumWeightedMassDensity J (continuumTruncatedLogWeight μ n) Eabs v))
    (hBound : ∀ n, continuumWeightedXNorm J (continuumTruncatedLogWeight μ n) Eabs v≤
      C*(‖(continuumTruncatedSource_memLp μ hm hμ s hS n).toLp _‖+‖continuumBallMultiplier L (J none v)‖)) :
    Integrable (continuumWeightedKineticDensity J μ v) ∧
    Integrable (continuumWeightedMassDensity J μ Eabs v) ∧
    continuumWeightedXNorm J μ Eabs v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖) := by
  let B := C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖)
  have hB : 0≤B := by positivity
  have hX (n : ℕ) : continuumWeightedXNorm J (continuumTruncatedLogWeight μ n) Eabs v≤B :=
    (hBound n).trans (mul_le_mul_of_nonneg_left (add_le_add_left (continuumTruncatedSource_norm_le μ hm hμ s hS n) _) hC)
  have hSum (n : ℕ) : (∫ x,continuumWeightedKineticDensity J (continuumTruncatedLogWeight μ n) v x)+
       (∫ x,continuumWeightedMassDensity J (continuumTruncatedLogWeight μ n) Eabs v x)≤B^2 := by
    have hk : 0≤∫ x,continuumWeightedKineticDensity J (continuumTruncatedLogWeight μ n) v x := by
      apply integral_nonneg_of_ae
      filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
      exact continuumWeightedKineticDensity_nonneg J _ v x (by simpa using hx)
    have hMass : 0≤∫ x,continuumWeightedMassDensity J (continuumTruncatedLogWeight μ n) Eabs v x :=
      integral_nonneg (fun x => continuumWeightedMassDensity_nonneg J _ Eabs hE v x)
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hX n) 2
    unfold continuumWeightedXNorm at hs
    rwa [Real.sq_sqrt (add_nonneg hk hMass)] at hs
  obtain ⟨hK,hM,hSum'⟩ := continuumTruncatedWeightDensities_fatou J μ hm hμ Eabs hE v (B^2) (sq_nonneg _) hKI hMI hSum
  refine ⟨hK,hM,?_⟩
  unfold continuumWeightedXNorm
  exact (Real.sqrt_le_left hB).2 hSum'

end MolecularGround
