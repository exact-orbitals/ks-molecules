module
public import MolecularGround.Analysis.ContinuumThresholdWeakScale
public import MolecularGround.Analysis.ContinuumThresholdUnitTwoEnergy
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Sequential compactness excludes failure of a uniform small-energy
estimate on an arbitrary fixed set of admissible contour phases. -/
theorem continuumThresholdUniformEstimate
    (hLC : LocalCompactness) (J : ContinuumJetIndex→H→L[ℂ] ContinuumL2)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i=>J (some i) u))
    (A : ℂ→H→L[ℂ] H) (U : Set ℂ)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (R : ℝ) (hR : 1≤R)
    (hτ : ∀ r,|r*deriv θ r|≤1) (hleft : ∀ r≤R,θ r=0)
    (L C : ℝ) (hC : 0<C)
    (hBasic : ∀ E∈U, ‖E‖≤1 → ∀ (v : H) (s : R3→ℂ) (hS : MemLp (continuumRadiusMass s) 2 volume),
      ContinuumWeakEquation J (A E) (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
      Integrable (continuumWeightedMassDensity J (fun _=>0) ‖E‖ v) ∧
      continuumWeightedXNorm J (fun _=>0) ‖E‖ v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖))
    (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (hComparison : ∀ j : ContinuumTestIndex R,ContinuumThresholdIndexHigher j →
      ∃ y : ℕ→H, ∃ hInv : ∀ m,MemLp (continuumInverseRadiusMass (J none (y m))) 2 volume,
      ∃ hRad : ∀ m,MemLp (continuumRadiusMass (J none (y m))) 2 volume,
      Tendsto (fun m=>t m*‖(hRad m).toLp _‖) atTop (𝓝 0) ∧
      ∀ m,ContinuumWeakEquation J (A ((t m:ℂ)*Complex.I)) (fun x=>continuumPhysicalSlope θ ‖x‖) (y m) (continuumThresholdIndexRaw θ j))
    (hEnergy : ∀ E F v y s g,
      ContinuumWeakEquation J (A E) (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
      ContinuumWeakEquation J (A F) (fun x=>continuumPhysicalSlope θ ‖x‖) y g →
      continuumBilinearIntegral (J none v) (fun x=>continuumPhysicalSlope θ ‖x‖) g =
      continuumBilinearIntegral (J none y) (fun x=>continuumPhysicalSlope θ ‖x‖) s +
      (E-F)*continuumBilinearIntegral (J none v) (fun x=>continuumPhysicalSlope θ ‖x‖) (J none y)) :
    ∃ δ K,0<δ ∧ 0<K ∧ ∀ E∈U, ‖E‖≤δ →
      ∀ (v : H) (s : R3→ℂ) (hS : MemLp (continuumRadiusMass s) 2 volume),
      ContinuumWeakEquation J (A E) (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
      continuumWeightedXNorm J (fun _=>0) ‖E‖ v≤K*‖hS.toLp _‖ := by
  classical
  by_contra hNot
  have hBad (n : ℕ) : ∃ E∈U, ‖E‖≤((n:ℝ)+1)⁻¹ ∧
      ∃ (v : H) (s : R3→ℂ) (hS : MemLp (continuumRadiusMass s) 2 volume),
      ContinuumWeakEquation J (A E) (fun x=>continuumPhysicalSlope θ ‖x‖) v s ∧
      (n+1:ℝ)*‖hS.toLp _‖<continuumWeightedXNorm J (fun _=>0) ‖E‖ v := by
    by_contra hb
    apply hNot
    refine ⟨((n:ℝ)+1)⁻¹,n+1,by positivity,by positivity,?_⟩
    intro E hEU hE v s hS hv
    exact le_of_not_gt (fun h=>hb ⟨E,hEU,hE,v,s,hS,hv,h⟩)
  choose E hEU hE v s hS hv hV using hBad
  let X := fun n=>continuumWeightedXNorm J (fun _=>0) ‖E n‖ (v n)
  have hXp (n : ℕ) : 0<X n := (mul_nonneg (by positivity : 0≤(n:ℝ)+1) (norm_nonneg _)).trans_lt (hV n)
  have hE1 (n : ℕ) : ‖E n‖≤1 := (hE n).trans (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : 0≤(n:ℝ))] : 1≤(n:ℝ)+1))
  let c := fun n=>(((X n)⁻¹:ℝ):ℂ)
  let w := fun n=>c n • v n
  let f := fun n x=>c n*s n x
  have hcn (n : ℕ) : ‖c n‖=(X n)⁻¹ := Complex.norm_real _ |>.trans (Real.norm_of_nonneg (inv_nonneg.mpr (hXp n).le))
  have hw (n : ℕ) : ContinuumWeakEquation J (A (E n)) (fun x=>continuumPhysicalSlope θ ‖x‖) (w n) (f n) :=
    continuumWeakEquation_smul J _ _ _ _ _ (hv n)
  choose hf hfNorm using fun n=>continuumRadiusMass_smul (s n) (c n) (hS n)
  have hfB (n : ℕ) : ‖(hf n).toLp _‖ ≤ ((n:ℝ)+1)⁻¹ := by
    change ‖(hf n).toLp _‖≤_
    rw [hfNorm n,hcn]
    have h := (hV n).le
    apply le_of_mul_le_mul_right _ (hXp n)
    have he : (X n)⁻¹*‖(hS n).toLp _‖*X n=‖(hS n).toLp _‖ := by field_simp [(hXp n).ne']
    rw [he]
    have h1 : ‖(hS n).toLp _‖≤X n/((n:ℝ)+1) := by
      apply (le_div_iff₀ (by positivity : 0<(n:ℝ)+1)).2
      change ((n:ℝ)+1)*‖(hS n).toLp _‖≤X n at h
      nlinarith only [h]
    simpa [div_eq_mul_inv,mul_comm] using h1
  have htInv : Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def,Nat.cast_add] using tendsto_inv_atTop_nhds_zero_nat.comp (strictMono_nat_of_lt_succ (by intro n;omega) : StrictMono (fun n : ℕ=>n+1)).tendsto_atTop
  have hr : Tendsto (fun n=>‖(hf n).toLp _‖) atTop (𝓝 0) := squeeze_zero (fun n=>norm_nonneg _) hfB htInv
  have hEt : Tendsto E atTop (𝓝 0) := squeeze_zero_norm hE htInv
  have hMI (n : ℕ) := (hBasic (E n) (hEU n) (hE1 n) (w n) (f n) (hf n) (hw n)).1
  have hUnit (n : ℕ) : continuumWeightedXNorm J (fun _=>0) ‖E n‖ (w n)=1 := by
    have h := continuumThresholdBaseNorm_smul J hG ‖E n‖ (norm_nonneg _) (v n) (c n)
      (hBasic (E n) (hEU n) (hE1 n) (v n) (s n) (hS n) (hv n)).1
    change continuumWeightedXNorm J (fun _=>0) ‖E n‖ (c n • v n)=_
    rw [h.2,hcn]
    exact inv_mul_cancel₀ (hXp n).ne'
  apply continuumThresholdUnitTwoEnergy hLC J hG w E hEt f hf hr hMI hUnit L C hC
    (fun n=>by have h := (hBasic (E n) (hEU n) (hE1 n) (w n) (f n) (hf n) (hw n)).2; rwa [hUnit n] at h)
    θ hθ R hR hτ hleft t ht
  intro j hj
  obtain ⟨y,hInv,hRad,hLim,hy⟩ := hComparison j hj
  exact ⟨y,hInv,hRad,hLim,fun n m=>hEnergy _ _ _ _ _ _ (hw n) (hy m)⟩

end MolecularGround
