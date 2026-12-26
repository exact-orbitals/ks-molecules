module

public import MolecularGround.Analysis.ContinuumThresholdMass

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bound for the previous contour and the basic estimate at one energy in the overlap give
uniform bounds of the comparison solutions, also with the weight of the radius. -/
theorem continuumThresholdComparisonBound
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (μ : ℝ → ℝ) (hm : ContDiff ℝ ∞ μ)
    (hμp : ∀ r,0≤μ r) (L C₁ Cprev Cμ Eabs : ℝ)
    (hL : 0≤L) (hC₁ : 0≤C₁) (hCprev : 0≤Cprev) (hCμ : 0≤Cμ) (hE : 0≤Eabs)
    (hμB : ∀ r,0≤r → r*Real.exp (-μ r)≤Cμ)
    (v y : H) (g : R3 → ℂ) (hg : MemLp g 2 volume)
    (hS : MemLp (continuumWeightedSourceRight μ g) 2 volume)
    (hSNorm : ‖hS.toLp _‖≤Real.sqrt L*‖hg.toLp _‖)
    (hvInv : MemLp (continuumInverseRadiusMass (J none v)) 2 volume)
    (hvB : ‖hvInv.toLp _‖≤Cprev*Real.sqrt L*‖hg.toLp _‖)
    (hMatch : continuumBallMultiplier L (J none y)=continuumBallMultiplier L (J none v))
    (hKI : Integrable (continuumWeightedKineticDensity J μ y))
    (hMI : Integrable (continuumWeightedMassDensity J μ Eabs y))
    (hEstimate : continuumWeightedXNorm J μ Eabs y≤C₁*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none y)‖)) :
    let K := max 1 Cμ*C₁*Real.sqrt L*(1+Cprev*Real.sqrt L)
    ∃ hyInv : MemLp (continuumInverseRadiusMass (J none y)) 2 volume,
    ∃ hyRad : MemLp (continuumRadiusMass (J none y)) 2 volume,
    ‖hyInv.toLp _‖≤K*‖hg.toLp _‖ ∧ ‖hyRad.toLp _‖≤K*‖hg.toLp _‖ := by
  intro K
  have hBall := continuumThresholdBallMass_le (J none v) L hL ((Lp.memLp (J none v)).restrict _) hvInv
  have hBallEq : ‖continuumBallMultiplier L (J none v)‖=Real.sqrt (∫ x in ball (0:R3) L,‖J none v x‖^2) := by
    rw [←continuumBallMultiplier_normSq,Real.sqrt_sq (norm_nonneg _)]
  rw [←hBallEq,←hMatch] at hBall
  have hLoc := hBall.trans (mul_le_mul_of_nonneg_left hvB (Real.sqrt_nonneg _))
  let hF := continuumWeightedSourceLeft_memLp J μ Eabs hE hm y hMI
  have hw := continuumThresholdWeightedMass_le_X J μ Eabs hE hm y hKI hMI
  have hW : ‖hF.toLp _‖≤C₁*Real.sqrt L*(1+Cprev*Real.sqrt L)*‖hg.toLp _‖ := by
    have h := hw.trans hEstimate
    have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add hSNorm hLoc) hC₁)
    nlinarith only [h']
  have hF' : MemLp (fun x=>(Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖J none y x‖) 2 volume := hF
  obtain ⟨hyInv,hI⟩ := continuumThresholdUnweightedInverse_norm (J none y) μ hm.continuous hμp hF'
  let hyRad := continuumThresholdRadiusMass_memLp (J none y) μ hm.continuous Cμ hCμ hμB hF'
  have hR := continuumThresholdRadiusMass_norm (J none y) μ hm.continuous Cμ hCμ hμB hF'
  have hBase : 0≤C₁*Real.sqrt L*(1+Cprev*Real.sqrt L)*‖hg.toLp _‖ := by positivity
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) Cμ) hBase
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) Cμ) hBase
  refine ⟨hyInv,hyRad,?_,?_⟩
  · have h := hI.trans hW
    unfold K
    nlinarith only [h,h1]
  · have h := hR.trans (mul_le_mul_of_nonneg_left hW hCμ)
    unfold K
    nlinarith only [h,h2]

end MolecularGround
