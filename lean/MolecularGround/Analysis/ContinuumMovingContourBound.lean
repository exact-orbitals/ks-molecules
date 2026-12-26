module
public import MolecularGround.Analysis.ContinuumThresholdSheetData
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Moving the outer turn preserves the inner solution and gives a uniform
X estimate for every source supported in the common ball. The constant
does not depend on the turn radius or energy. -/
theorem Molecule.ContinuumThresholdSheetData.moving_bound
    {mol : Molecule} {W : ContinuumPhysicalH1→L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 1≤R} {hQ : ∀ i,4*‖mol.position i‖+1≤R}
    (P : mol.ContinuumThresholdSheetData W R hR hQ) (hLC : LocalCompactness)
    (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R) :
    ∃ D>0,∀ j : Fin 4,∀ S ρ α : ℝ,P.S₀≤S → 0<ρ → ρ≤P.κ →
      ρ*(S*Real.exp P.w)≤P.ε₁ →
      let a := continuumThresholdGridAngle P.η P.δ j
      let θ := continuumTurningAngle R P.η S P.w a
      let J := continuumPhysicalH1Jet
      4*P.η≤2*a+α → 2*a+α≤Real.pi-4*P.η →
      ∃ hθ : ContDiff ℝ ∞ θ,∃ hτ : ∀ r,|r*deriv θ r|≤1,
      let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
      let T := mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ
      IsUnit T ∧ ∀ (g : R3→ℂ) (hg : MemLp g 2 volume), (∀ x∉ball (0:R3) P.L,g x=0) →
        ∃ y : ContinuumPhysicalH1,
        ContinuumWeakEquation J T (fun x=>continuumPhysicalSlope θ ‖x‖) y g ∧
        Integrable (continuumWeightedKineticDensity J (fun _=>0) y) ∧
        Integrable (continuumWeightedMassDensity J (fun _=>0) ρ y) ∧
        continuumWeightedXNorm J (fun _=>0) ρ y≤D*‖hg.toLp _‖ := by
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hL0 : 0<P.L := by linarith [P.hL]
  have hCμ : 0≤2*P.Lμ := by linarith [P.hL,P.hLμ]
  have hCP : 0<P.C := P.hC
  have hKP : 0<P.K := P.hK
  let K := max 1 (2*P.Lμ)*P.C*Real.sqrt P.L*(1+P.K*Real.sqrt P.L)
  have hK : 0≤K := by unfold K;positivity
  let D := P.C*Real.sqrt P.L*(1+K)
  have hD : 0<D := by unfold D;positivity
  refine ⟨D,hD,?_⟩
  intro j S ρ α hS hρ hρκ hρS a θ J hα hα'
  let θ₀ := continuumTurningAngle R P.η P.S₀ P.w a
  let A₀ := P.S₀*Real.exp P.w
  let A₁ := S*Real.exp P.w
  have hA₀ : R≤A₀ := (by linarith [P.hL] : R≤P.L).trans (P.hS₀.trans
    (le_mul_of_one_le_right (by linarith [P.hS₀] : 0≤P.S₀) (Real.one_le_exp_iff.mpr P.hw.le)))
  have hA₁ : R≤A₁ := hA₀.trans (mul_le_mul_of_nonneg_right hS (Real.exp_nonneg _))
  obtain ⟨ha,ha'⟩ := continuumThresholdGridAngle_range P.η P.δ P.hη P.hδ j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨hθ₀,hτ₀,hPrev⟩ := P.grid j
  obtain ⟨hθ₀',hτ₀',hRange₀,hFlat₀,hCommon₀,hTail₀,hEst₀⟩ := P.turn a P.S₀ ha ha' le_rfl
  obtain ⟨hθ,hτ,hRange,hFlat,hCommon,hTail,hEst⟩ := P.turn a S ha ha' hS
  let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
  let T₀ := mol.continuumContourOperator W θ₀ hθ₀ E R 1 hR0 (by norm_num) hQ hτ₀
  let T := mol.continuumContourOperator W θ hθ E R 1 hR0 (by norm_num) hQ hτ
  have hB₀ (r : ℝ) : |θ₀ r|≤4 := by
    have h : 0≤θ₀ r ∧ θ₀ r≤a := hRange₀ r
    rw [abs_of_nonneg h.1]
    linarith [h.2,ha',P.hδ',Real.pi_lt_four]
  have hB₁ (r : ℝ) : |θ r|≤4 := by
    have h : 0≤θ r ∧ θ r≤a := hRange r
    rw [abs_of_nonneg h.1]
    linarith [h.2,ha',P.hδ',Real.pi_lt_four]
  have hAngle (r : ℝ) (_ : r≥R) : |θ₀ r-θ r|<2*Real.pi := by
    have h0 : 0≤θ₀ r ∧ θ₀ r≤a := hRange₀ r
    have h1 : 0≤θ r ∧ θ r≤a := hRange r
    exact abs_lt.2 ⟨by linarith [h0.1,h1.2,ha',P.hδ',Real.pi_pos],by linarith [h0.2,h1.1,ha',P.hδ',Real.pi_pos]⟩
  have hEq (r : ℝ) (hr : r<P.L) : θ₀ r=θ r :=
    (hCommon₀ r (hr.le.trans P.hS₀)).trans (hCommon r (hr.le.trans (P.hS₀.trans hS))).symm
  have hP := hPrev ρ α hρ hρκ hα hα'
  have hNew v g hS' hv := hEst P.μ (Or.inr rfl) ρ α hρ.le (hρκ.trans P.hκ1) hρS hα hα' v g hS' hv
  have hComp := mol.continuumThresholdCommonComparison hLC W Cpot hCpot hW hWkin θ₀ θ hθ₀ hθ
    R A₀ A₁ (1/16) 4 a a (Real.pi/2) α ρ P.L hR0 hA₀ hA₁ (by norm_num) (by norm_num) (by norm_num)
    hρ hL0.le hN hFlat₀ hFlat hTail₀ hTail hB₀ hB₁ hτ₀ hτ
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [P.hη]) (by linarith [P.hη])
    (by linarith [P.hη]) (by linarith [P.hη]) hAngle hEq P.μ P.hμ P.hμp P.hμflat P.K P.C (2*P.Lμ)
    P.hK.le P.hC.le hCμ P.hTail hP.1 hP.2 hNew
  refine ⟨hθ,hτ,hComp.1,?_⟩
  intro g hg hg0
  obtain ⟨y,hyInv,hyRad,hy,hyInvB,hyRadB⟩ := hComp.2 g hg hg0
  obtain ⟨hS0,hS0N⟩ := continuumThresholdCompactSource_norm g (fun _=>0) P.L hL0.le hg continuous_const hg0 (by simp)
  obtain ⟨hKI,hMI,hX⟩ := hEst (fun _=>0) (Or.inl rfl) ρ α hρ.le (hρκ.trans P.hκ1) hρS hα hα' y g hS0 hy
  have hBall := continuumThresholdBallMass_le (J none y) P.L hL0.le ((Lp.memLp _).restrict _) hyInv
  have hBallEq : ‖continuumBallMultiplier P.L (J none y)‖=Real.sqrt (∫ x in ball (0:R3) P.L,‖J none y x‖^2) := by
    rw [←continuumBallMultiplier_normSq,Real.sqrt_sq (norm_nonneg _)]
  rw [←hBallEq] at hBall
  have hh := hBall.trans (mul_le_mul_of_nonneg_left hyInvB (Real.sqrt_nonneg _))
  exact ⟨y,hy,hKI,hMI,hX.trans (by
    have h := mul_le_mul_of_nonneg_left (add_le_add hS0N hh) P.hC.le
    change _≤D*‖hg.toLp _‖
    unfold D
    nlinarith only [h])⟩

end MolecularGround
