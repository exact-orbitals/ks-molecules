module
public import MolecularGround.Analysis.ContinuumThresholdBaseScale
public import MolecularGround.Analysis.ContinuumThresholdMass
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Applying the polynomially weighted exterior estimate to a
comparison family upgrades its vanishing scaled unweighted norm to the
radius-weighted vanishing needed in the two-energy identity. -/
theorem continuumThresholdWeightedComparison_limit
    (J : ContinuumJetIndex→H→L[ℂ] ContinuumL2)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i=>J (some i) u))
    (u : ℕ→H) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht0 : Tendsto t atTop (𝓝 0))
    (μ : ℝ→ℝ) (hμ : ContDiff ℝ ∞ μ) (hμp : ∀ r,0≤μ r)
    (L C K Cμ : ℝ) (hL : 0≤L) (hC : 0≤C) (hK : 0≤K) (hCμ : 0≤Cμ)
    (hμB : ∀ r≥0,r*Real.exp (-μ r)≤Cμ)
    (hI0 : ∀ n,Integrable (continuumWeightedMassDensity J (fun _=>0) (t n) (u n)))
    (hKμ : ∀ n,Integrable (continuumWeightedKineticDensity J μ (u n)))
    (hIμ : ∀ n,Integrable (continuumWeightedMassDensity J μ (t n) (u n)))
    (hb : ∀ n,continuumWeightedXNorm J μ (t n) (u n)≤C*(K+‖continuumBallMultiplier L (J none (u n))‖))
    (h0 : Tendsto (fun n=>continuumWeightedXNorm J (fun _=>0) (t n) ((t n:ℂ) • u n)) atTop (𝓝 0)) :
    ∃ hR : ∀ n,MemLp (continuumRadiusMass (J none (u n))) 2 volume,
      Tendsto (fun n=>t n*‖(hR n).toLp _‖) atTop (𝓝 0) := by
  have hK0 (n : ℕ) : Integrable (continuumWeightedKineticDensity J (fun _=>0) (u n)) :=
    (continuumWeightedKineticDensity_integral J hG (fun _=>0) (u n) (u n)
      (by filter_upwards [] with x; simp)
      (by intro i; filter_upwards [] with x; simp)).1
  let hF := fun n=>continuumWeightedSourceLeft_memLp J μ (t n) (ht n).le hμ (u n) (hIμ n)
  let hF0 := fun n=>continuumWeightedSourceLeft_memLp J (fun _=>0) (t n) (ht n).le contDiff_const (u n) (hI0 n)
  have hEq0 (n : ℕ) : continuumWeightedSourceLeft J (fun _=>0) (u n) = continuumInverseRadiusMass (J none (u n)) := by
    funext x
    unfold continuumWeightedSourceLeft continuumInverseRadiusMass
    rw [Real.exp_zero,mul_one]
  have hF0' (n : ℕ) : MemLp (continuumInverseRadiusMass (J none (u n))) 2 volume := by
    rw [←hEq0 n]
    exact hF0 n
  let hR := fun n=>continuumThresholdRadiusMass_memLp (J none (u n)) μ hμ.continuous Cμ hCμ hμB (hF n)
  refine ⟨hR,?_⟩
  have hLoc (n : ℕ) : ‖continuumBallMultiplier L (J none (u n))‖ ≤ Real.sqrt L*continuumWeightedXNorm J (fun _=>0) (t n) (u n) := by
    have h := continuumThresholdBallMass_le (J none (u n)) L hL ((Lp.memLp _).restrict _) (hF0' n)
    have he : ‖continuumBallMultiplier L (J none (u n))‖=Real.sqrt (∫ x in ball (0:R3) L,‖J none (u n) x‖^2) := by
      rw [←continuumBallMultiplier_normSq,Real.sqrt_sq (norm_nonneg _)]
    rw [he]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have h1 := continuumThresholdWeightedMass_le_X J (fun _=>0) (t n) (ht n).le contDiff_const (u n) (hK0 n) (hI0 n)
    change ‖(hF0 n).toLp _‖ ≤ _ at h1
    rw [Lp.norm_toLp] at h1 ⊢
    rwa [hEq0 n] at h1
  have hLoc0 : Tendsto (fun n=>t n*‖continuumBallMultiplier L (J none (u n))‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n=>Real.sqrt L*continuumWeightedXNorm J (fun _=>0) (t n) ((t n:ℂ) • u n)) atTop (𝓝 0) := by simpa using h0.const_mul (Real.sqrt L)
    apply squeeze_zero (fun n=>mul_nonneg (ht n).le (norm_nonneg _)) (fun n=>?_) hlim
    rw [(continuumThresholdBaseNorm_smul J hG (t n) (ht n).le (u n) (t n:ℂ) (hI0 n)).2,Complex.norm_real,Real.norm_of_nonneg (ht n).le]
    have hh := mul_le_mul_of_nonneg_left (hLoc n) (ht n).le
    nlinarith only [hh]
  have hLim : Tendsto (fun n=>Cμ*C*(t n*K+t n*‖continuumBallMultiplier L (J none (u n))‖)) atTop (𝓝 0) := by
    simpa using ((ht0.mul_const K).add hLoc0).const_mul (Cμ*C)
  apply squeeze_zero (fun n=>mul_nonneg (ht n).le (norm_nonneg _)) (fun n=>?_) hLim
  have h1 := continuumThresholdRadiusMass_norm (J none (u n)) μ hμ.continuous Cμ hCμ hμB (hF n)
  have h2 := continuumThresholdWeightedMass_le_X J μ (t n) (ht n).le hμ (u n) (hKμ n) (hIμ n)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hb n)) hCμ)
  have h4 := mul_le_mul_of_nonneg_left h3 (ht n).le
  nlinarith only [h4]

end MolecularGround
