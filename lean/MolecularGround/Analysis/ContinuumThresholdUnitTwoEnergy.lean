module
public import MolecularGround.Analysis.ContinuumThresholdUnitCompact
public import MolecularGround.Analysis.ContinuumThresholdTwoLimits
public import MolecularGround.Analysis.ContinuumThresholdGeneratorSource
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The two-energy comparison with scaled radius-weighted resolvents
forces the analytic matrix elements of every violating unit sequence to
vanish. This is the threshold contradiction without a zero-energy state. -/
theorem continuumThresholdUnitTwoEnergy
    (hLC : LocalCompactness) (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i=>J (some i) u))
    (v : ℕ→H) (E : ℕ→ℂ) (hE : Tendsto E atTop (𝓝 0))
    (s : ℕ→R3→ℂ) (hS : ∀ n,MemLp (continuumRadiusMass (s n)) 2 volume)
    (hr : Tendsto (fun n=>‖(hS n).toLp _‖) atTop (𝓝 0))
    (hMI : ∀ n,Integrable (continuumWeightedMassDensity J (fun _=>0) ‖E n‖ (v n)))
    (hUnit : ∀ n,continuumWeightedXNorm J (fun _=>0) ‖E n‖ (v n)=1)
    (L C : ℝ) (hC : 0<C)
    (hBasic : ∀ n,1≤C*(‖(hS n).toLp _‖+‖continuumBallMultiplier L (J none (v n))‖))
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (R : ℝ) (hR : 1≤R)
    (hτ : ∀ r,|r*deriv θ r|≤1) (hleft : ∀ r≤R,θ r=0)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (hComparison : ∀ (j : ContinuumTestIndex R), ContinuumThresholdIndexHigher j →
      ∃ y : ℕ→H,
      ∃ hInv : ∀ m,MemLp (continuumInverseRadiusMass (J none (y m))) 2 volume,
      ∃ hRad : ∀ m,MemLp (continuumRadiusMass (J none (y m))) 2 volume,
      Tendsto (fun m=>t m*‖(hRad m).toLp _‖) atTop (𝓝 0) ∧
      ∀ n m, continuumBilinearIntegral (J none (v n)) (fun x=>continuumPhysicalSlope θ ‖x‖) (continuumThresholdIndexRaw θ j) =
        continuumBilinearIntegral (J none (y m)) (fun x=>continuumPhysicalSlope θ ‖x‖) (s n)+
          (E n-(t m:ℂ)*Complex.I)*continuumBilinearIntegral (J none (v n))
            (fun x=>continuumPhysicalSlope θ ‖x‖) (J none (y m))) : False := by
  have hKI (n : ℕ) := (continuumWeightedKineticDensity_integral J hG (fun _=>0) (v n) (v n)
    (by filter_upwards [] with x; simp)
    (by intro i; filter_upwards [] with x; simp)).1
  have hF (n : ℕ) := continuumWeightedSourceLeft_memLp J (fun _=>0) ‖E n‖ (norm_nonneg _) contDiff_const (v n) (hMI n)
  have hEq0 (n : ℕ) : continuumWeightedSourceLeft J (fun _=>0) (v n) = continuumInverseRadiusMass (J none (v n)) := by
    funext x
    unfold continuumWeightedSourceLeft continuumInverseRadiusMass
    rw [Real.exp_zero,mul_one]
  have hvInv (n : ℕ) : MemLp (continuumInverseRadiusMass (J none (v n))) 2 volume := by
    rw [←hEq0 n]
    exact hF n
  have hvB (n : ℕ) : ‖(hvInv n).toLp _‖≤1 := by
    have h := continuumThresholdWeightedMass_le_X J (fun _=>0) ‖E n‖ (norm_nonneg _) contDiff_const (v n) (hKI n) (hMI n)
    change ‖(hF n).toLp _‖ ≤ _ at h
    rw [hUnit n] at h
    rw [Lp.norm_toLp] at h ⊢
    rwa [hEq0 n] at h
  have hPair (j : ContinuumTestIndex R) (hj : ContinuumThresholdIndexHigher j) :
      Tendsto (fun n=>∫ x,continuumPhysicalSlope θ ‖x‖*J none (v n) x*continuumThresholdIndexRaw θ j x) atTop (𝓝 0) := by
    let g := continuumThresholdIndexRaw θ j
    obtain ⟨y,hInv,hRad,hLim,hEq⟩ := hComparison j hj
    have hz : Tendsto (fun m=>2*‖(hRad m).toLp _‖*‖(t m:ℂ)*Complex.I‖) atTop (𝓝 0) := by
      have hLim2 : Tendsto (fun m=>2*(t m*‖(hRad m).toLp _‖)) atTop (𝓝 0) := by simpa using hLim.const_mul 2
      apply hLim2.congr
      intro m
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (ht m).le]
      ring
    let τ := fun r=>r*deriv θ r
    have h := continuumThresholdPairing_twoLimits
      (fun n=>continuumBilinearIntegral (J none (v n)) (fun x=>continuumPhysicalSlope θ ‖x‖) g)
      E (fun m=>(t m:ℂ)*Complex.I) (fun n=>‖(hS n).toLp _‖)
      (fun m=>2*‖(hInv m).toLp _‖) (fun m=>2*‖(hRad m).toLp _‖) hr hE
      (fun _=>by positivity) (fun _=>by positivity) hz (by
        intro n m
        have h1 := continuumThresholdPairing_bound (J none (y m)) (s n) θ τ 1 (by norm_num) hτ (hInv m) (hS n)
        have h2 := continuumThresholdPairing_bound (J none (v n)) (J none (y m)) θ τ 1 (by norm_num) hτ (hvInv n) (hRad m)
        have h2' := h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hvB n) (norm_nonneg _)) (by norm_num : 0≤(1:ℝ)+1))
        rw [hEq n m]
        have hTri := norm_add_le (continuumBilinearIntegral (J none (y m)) (fun x=>continuumPhysicalSlope θ ‖x‖) (s n))
          ((E n-(t m:ℂ)*Complex.I)*continuumBilinearIntegral (J none (v n)) (fun x=>continuumPhysicalSlope θ ‖x‖) (J none (y m)))
        rw [norm_mul] at hTri
        exact hTri.trans (by
          have h2'' := mul_le_mul_of_nonneg_left h2' (norm_nonneg (E n-(t m:ℂ)*Complex.I))
          change ‖continuumBilinearIntegral (J none (y m)) (fun x=>continuumPhysicalSlope θ ‖x‖) (s n)‖ ≤ _ at h1
          change ‖E n-(t m:ℂ)*Complex.I‖*‖continuumBilinearIntegral (J none (v n)) (fun x=>continuumPhysicalSlope θ ‖x‖) (J none (y m))‖ ≤ _ at h2''
          nlinarith only [h1,h2'']))
    apply h.congr
    intro n
    unfold continuumBilinearIntegral
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  apply continuumThresholdUnitCompact hLC J hG v (fun n=>‖E n‖) (fun n=>‖(hS n).toLp _‖) (fun _=>norm_nonneg _) hMI hUnit L C hC hr hBasic
    θ hθ.continuous R hR (continuumPhysicalSlope θ) (continuumPhysicalSlope_measurable θ hθ) 2 (by norm_num)
    (by intro r; exact (continuumPhysicalSlope_bound θ 1 hτ r).trans (by norm_num))
    (fun r _=>continuumPhysicalSlope_nonzero θ r) (continuumPhysicalSlope_inner θ hθ R hleft)
  · intro m hm S hS'
    exact hPair (.tail m (by omega) S hS') hm
  · intro g hg hg0
    let f := hg.toLp g
    have hf : ∀ᵐ x ∂volume,R<‖x‖ → f x=0 := by
      filter_upwards [hg.coeFn_toLp] with x hx hr
      exact hx.trans (hg0 x hr)
    apply (hPair (.inner f hf) trivial).congr
    intro n
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [show continuumThresholdIndexRaw θ (.inner f hf) x=f x from rfl,hx]

end MolecularGround

