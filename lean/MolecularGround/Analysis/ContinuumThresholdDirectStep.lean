module

public import MolecularGround.Analysis.ContinuumThresholdDirectAbsorb
public import MolecularGround.Analysis.ContinuumThresholdLocalTest

open MeasureTheory Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- One direct threshold induction step from the previous contour's
compact-source resolvent comparison. No weak compactness or limiting
zero-energy solution occurs in this implication. -/
theorem continuumThresholdDirectStep
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (AE AF : H →L[ℂ] H) (θ τ : ℝ → ℝ) (hθ : Measurable θ) (hτm : Measurable τ)
    (E F : ℂ) (L T C₁ K : ℝ) (hT : 0≤T) (hτ : ∀ r,|τ r|≤T)
    (hC₁ : 0≤C₁) (hK : 0≤K) (hE : ‖E‖≤‖F‖) (hSmall : 4*C₁*((1+T)*K)*‖F‖≤1)
    (v : H) (s : R3 → ℂ) (X : ℝ) (hX : 0≤X)
    (hS : MemLp (continuumRadiusMass s) 2 volume)
    (hvInv : MemLp (continuumInverseRadiusMass (J none v)) 2 volume)
    (hvX : ‖hvInv.toLp _‖≤X) :
    let q : R3 → ℂ := fun x=>continuumContourQP (θ ‖x‖) (τ ‖x‖)
    let R := Real.sqrt (∫ x in ball (0:R3) L,‖J none v x‖^2)
    ContinuumWeakEquation J AE q v s →
    (∀ y g, ContinuumWeakEquation J AF q y g →
       continuumBilinearIntegral (J none v) q g=continuumBilinearIntegral (J none y) q s+(E-F)*continuumBilinearIntegral (J none v) q (J none y)) →
    X≤C₁*(‖hS.toLp _‖+R) →
    (∀ g : R3 → ℂ,∀ hg : MemLp g 2 volume,
      (∀ x∉ball (0:R3) L,g x=0) →
      ∃ y : H, ∃ hyInv : MemLp (continuumInverseRadiusMass (J none y)) 2 volume,
      ∃ hyRad : MemLp (continuumRadiusMass (J none y)) 2 volume,
      ContinuumWeakEquation J AF q y g ∧ ‖hyInv.toLp _‖≤K*‖hg.toLp _‖ ∧ ‖hyRad.toLp _‖≤K*‖hg.toLp _‖) →
    X≤2*C₁*(1+(1+T)*K)*‖hS.toLp _‖ := by
  intro q R hv hEnergy hBasic hComparison
  let g := continuumThresholdLocalTest (J none v) θ τ L
  have hg := continuumThresholdLocalTest_memLp (J none v) θ τ hθ hτm L ((Lp.memLp (J none v)).restrict _)
  have hg0 : ∀ x∉ball (0:R3) L,g x=0 := by intro x hx;simp [g,continuumThresholdLocalTest,hx]
  have hgN : ‖hg.toLp _‖≤R := continuumThresholdLocalTest_norm (J none v) θ τ hθ hτm L ((Lp.memLp (J none v)).restrict _)
  obtain ⟨y,hyInv,hyRad,hy,hyI,hyR⟩ := hComparison g hg hg0
  have hMass : ‖continuumBilinearIntegral (J none v) q g‖=R^2 :=
    continuumThresholdLocalTest_massSq (J none v) θ τ L ((Lp.memLp (J none v)).restrict _)
  have hLocal := continuumThresholdDirectLocalBound (J none v) (J none y) s g θ τ R T K E F
    hT hτ hK hvInv hyInv hS hyRad (Real.sqrt_nonneg _) hMass
    (hyI.trans (mul_le_mul_of_nonneg_left hgN hK)) (hyR.trans (mul_le_mul_of_nonneg_left hgN hK)) (hEnergy y g hy)
  have hNorm : ‖E-F‖≤‖E‖+‖F‖ := norm_sub_le _ _
  have hLocal' : R≤((1+T)*K)*(‖hS.toLp _‖+(‖E‖+‖F‖)*X) := by
    apply hLocal.trans
    gcongr
  exact continuumThresholdDirectAbsorb X ‖hS.toLp _‖ R C₁ ((1+T)*K) ‖E‖ ‖F‖ hX (norm_nonneg _)
    (Real.sqrt_nonneg _) hC₁ (by positivity) (norm_nonneg _) (norm_nonneg _) hSmall hE hBasic hLocal'

end MolecularGround
