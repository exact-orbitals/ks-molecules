module

public import MolecularGround.Analysis.ContinuumThresholdPairing
public import MolecularGround.Analysis.ContinuumThresholdEnergyAlgebra

open MeasureTheory Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- The direct fixed-overlap threshold estimate needs only the scalar
absorption, not a zero-energy completion or a limiting field. -/
theorem continuumThresholdDirectAbsorb (X S L C₁ C₂ E E₀ : ℝ)
    (hX : 0≤X) (hS : 0≤S) (hL : 0≤L) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (hE : 0≤E) (hE₀ : 0≤E₀) (hSmall : 4*C₁*C₂*E₀≤1) (hEE : E≤E₀)
    (hBasic : X≤C₁*(S+L)) (hLocal : L≤C₂*(S+(E+E₀)*X)) :
    X≤2*C₁*(1+C₂)*S := by
  have h1 : X≤C₁*(S+C₂*(S+(E+E₀)*X)) := hBasic.trans (mul_le_mul_of_nonneg_left (add_le_add_right hLocal S) hC₁)
  have h2 : C₁*C₂*(E+E₀)≤1/2 := by
    have hh := mul_le_mul_of_nonneg_left hEE (mul_nonneg hC₁ hC₂)
    nlinarith only [hh,hSmall]
  have h3 := mul_le_mul_of_nonneg_right h2 hX
  nlinarith only [h1,h3]

/-- Dividing the local mass square in the duality inequality is harmless,
including when that mass is zero. -/
theorem continuumThresholdLocalMass_divide (L K S X E : ℝ)
    (hL : 0≤L) (hK : 0≤K) (hS : 0≤S) (hX : 0≤X) (hE : 0≤E)
    (h : L^2≤K*(S+E*X)*L) : L≤K*(S+E*X) := by
  by_cases h0 : L=0
  · rw [h0];positivity
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) (lt_of_le_of_ne hL (Ne.symm h0))

/-- The explicit dual test against v converts a local L² bound into one
quadratic scalar inequality from the physical two-energy pairing. -/
theorem continuumThresholdDirectLocalBound
    (v y s g : R3 → ℂ) (θ τ : ℝ → ℝ) (R T K : ℝ) (E F : ℂ)
    (hT : 0≤T) (hτ : ∀ r,|τ r|≤T) (hK : 0≤K)
    (hv : MemLp (continuumInverseRadiusMass v) 2 volume)
    (hy : MemLp (continuumInverseRadiusMass y) 2 volume)
    (hS : MemLp (continuumRadiusMass s) 2 volume)
    (hyR : MemLp (continuumRadiusMass y) 2 volume)
    (hL : 0≤R)
    (hM : ‖continuumBilinearIntegral v (fun x=>continuumContourQP (θ ‖x‖) (τ ‖x‖)) g‖=R^2)
    (hyNorm : ‖hy.toLp _‖≤K*R) (hyRNorm : ‖hyR.toLp _‖≤K*R)
    (hEq : continuumBilinearIntegral v (fun x=>continuumContourQP (θ ‖x‖) (τ ‖x‖)) g=
      continuumBilinearIntegral y (fun x=>continuumContourQP (θ ‖x‖) (τ ‖x‖)) s+
      (E-F)*continuumBilinearIntegral v (fun x=>continuumContourQP (θ ‖x‖) (τ ‖x‖)) y) :
    R≤(1+T)*K*(‖hS.toLp _‖+‖E-F‖*‖hv.toLp _‖) := by
  have h1 := continuumThresholdPairing_bound y s θ τ T hT hτ hy hS
  have h2 := continuumThresholdPairing_bound v y θ τ T hT hτ hv hyR
  have h3 := congrArg norm hEq
  rw [hM] at h3
  have hTri := norm_add_le (continuumBilinearIntegral y (fun x=>continuumContourQP (θ ‖x‖) (τ ‖x‖)) s)
    ((E-F)*continuumBilinearIntegral v (fun x=>continuumContourQP (θ ‖x‖) (τ ‖x‖)) y)
  rw [norm_mul] at hTri
  have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyNorm (norm_nonneg (hS.toLp _))) (show 0≤1+T by positivity)
  have h2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyRNorm (norm_nonneg (hv.toLp _))) (show 0≤1+T by positivity)
  have h2'' := mul_le_mul_of_nonneg_left (h2.trans h2') (norm_nonneg (E-F))
  apply continuumThresholdLocalMass_divide R ((1+T)*K) ‖hS.toLp _‖ ‖hv.toLp _‖ ‖E-F‖ hL (by positivity) (by positivity) (by positivity) (by positivity)
  simp only [continuumBilinearIntegral] at h3 hTri
  nlinarith only [h3,hTri,h1,h1',h2'']

end MolecularGround
