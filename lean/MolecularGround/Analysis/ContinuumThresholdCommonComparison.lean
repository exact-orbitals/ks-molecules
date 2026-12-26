module
public import MolecularGround.Analysis.ContinuumContourCompareCommonSource
public import MolecularGround.Analysis.ContinuumThresholdComparisonBound
public import MolecularGround.Analysis.ContinuumThresholdGeneratorSource
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumBallMultiplier_eq_of_ae (L : ℝ) (f g : ContinuumL2)
    (h : ∀ᵐ x : R3,x∈ball (0:R3) L → f x=g x) :
    continuumBallMultiplier L f=continuumBallMultiplier L g := by
  apply Lp.ext
  filter_upwards [h,continuumBoundedMultiplier_ae (continuumBallIndicator L) 1 (by norm_num)
    (continuumBallIndicator_measurable L) (continuumBallIndicator_bound L) f,
    continuumBoundedMultiplier_ae (continuumBallIndicator L) 1 (by norm_num)
    (continuumBallIndicator_measurable L) (continuumBallIndicator_bound L) g] with x hx hf hg
  change (continuumBallMultiplier L f) x=continuumBallIndicator L x*f x at hf
  change (continuumBallMultiplier L g) x=continuumBallIndicator L x*g x at hg
  rw [hf,hg]
  by_cases hx' : x∈ball (0:R3) L
  · rw [hx hx']
  · simp [continuumBallIndicator,hx']

theorem continuumWeightedSourceRight_zero (s : R3→ℂ) :
    continuumWeightedSourceRight (fun _=>0) s=continuumRadiusMass s := by
  funext x
  unfold continuumWeightedSourceRight continuumRadiusMass
  rw [Real.exp_zero,mul_one]

theorem continuumWeightedSourceLeft_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : ContinuumJetIndex→H→L[ℂ] ContinuumL2) (v : H) :
    continuumWeightedSourceLeft J (fun _=>0) v=continuumInverseRadiusMass (J none v) := by
  funext x
  unfold continuumWeightedSourceLeft continuumInverseRadiusMass
  rw [Real.exp_zero,mul_one]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumThresholdCommonComparison (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ₀ θ₁ : ℝ→ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (R A₀ A₁ d B θend₀ θend₁ α₀ α ρ L : ℝ) (hR : 0<R) (hRA₀ : R≤A₀) (hRA₁ : R≤A₁)
    (hd : 0<d) (hB : 1≤B) (hdB : d*B≤1/4) (hρ : 0<ρ) (hL : 0≤L)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hleft₀ : ∀ r≤R,θ₀ r=0) (hleft₁ : ∀ r≤R,θ₁ r=0)
    (hright₀ : ∀ r≥A₀,θ₀ r=θend₀) (hright₁ : ∀ r≥A₁,θ₁ r=θend₁)
    (hθB₀ : ∀ r,|θ₀ r|≤B) (hθB₁ : ∀ r,|θ₁ r|≤B)
    (hτ₀ : ∀ r,|r*deriv θ₀ r|≤1) (hτ₁ : ∀ r,|r*deriv θ₁ r|≤1)
    (hα₀ : 0<α₀) (hα₀' : α₀<Real.pi)
    (hα₁ : 0<2*θend₀+α) (hα₁' : 2*θend₀+α<Real.pi)
    (hα₂ : 0<2*θend₁+α) (hα₂' : 2*θend₁+α<Real.pi)
    (hangle : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (hCommon : ∀ r<L,θ₀ r=θ₁ r)
    (μ : ℝ→ℝ) (hμ : ContDiff ℝ ∞ μ) (hμp : ∀ r,0≤μ r)
    (hμflat : ∀ r<L,μ r=0)
    (Cprev C₁ Cμ : ℝ) (hPrev : 0≤Cprev) (hC₁ : 0≤C₁) (hCμ : 0≤Cμ)
    (hμB : ∀ r≥0,r*Real.exp (-μ r)≤Cμ) :
    let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T₀ := mol.continuumContourOperator W θ₀ hθ₀ E R 1 hR (by norm_num) hQ hτ₀
    let T₁ := mol.continuumContourOperator W θ₁ hθ₁ E R 1 hR (by norm_num) hQ hτ₁
    let J := continuumPhysicalH1Jet
    IsUnit T₀ →
    (∀ (v : ContinuumPhysicalH1) (g : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight (fun _=>0) g) 2 volume),
      ContinuumWeakEquation J T₀ (fun x=>continuumPhysicalSlope θ₀ ‖x‖) v g →
      Integrable (continuumWeightedKineticDensity J (fun _=>0) v) ∧
      Integrable (continuumWeightedMassDensity J (fun _=>0) ρ v) ∧
      continuumWeightedXNorm J (fun _=>0) ρ v≤Cprev*‖hS.toLp _‖) →
    (∀ (v : ContinuumPhysicalH1) (g : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight μ g) 2 volume),
      ContinuumWeakEquation J T₁ (fun x=>continuumPhysicalSlope θ₁ ‖x‖) v g →
      Integrable (continuumWeightedKineticDensity J μ v) ∧ Integrable (continuumWeightedMassDensity J μ ρ v) ∧
      continuumWeightedXNorm J μ ρ v≤C₁*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖)) →
    let K := max 1 Cμ*C₁*Real.sqrt L*(1+Cprev*Real.sqrt L)
    IsUnit T₁ ∧ ∀ g : R3→ℂ,∀ hg : MemLp g 2 volume,
      (∀ x∉ball (0:R3) L,g x=0) →
      ∃ y : ContinuumPhysicalH1, ∃ hyInv : MemLp (continuumInverseRadiusMass (J none y)) 2 volume,
      ∃ hyRad : MemLp (continuumRadiusMass (J none y)) 2 volume,
      ContinuumWeakEquation J T₁ (fun x=>continuumPhysicalSlope θ₁ ‖x‖) y g ∧
      ‖hyInv.toLp _‖≤K*‖hg.toLp _‖ ∧ ‖hyRad.toLp _‖≤K*‖hg.toLp _‖ := by
  intro E hQ T₀ T₁ J hUnit hPrevEst hNewEst K
  have hComp := mol.continuumContour_compare_common_source hLC W Cpot hCpot hW hWkin θ₀ θ₁ hθ₀ hθ₁
    R A₀ A₁ d B θend₀ θend₁ α₀ α ρ 1 (by norm_num) hR hRA₀ hRA₁ hd hB hdB hρ hN hleft₀ hleft₁ hright₀ hright₁
    hθB₀ hθB₁ hτ₀ hτ₁ hα₀ hα₀' hα₁ hα₁' hα₂ hα₂' hangle
  have hZero : ∀ᵐ x : R3 ∂volume,continuumMomentRay θ₀ ‖x‖≠continuumMomentRay θ₁ ‖x‖ → (0:ContinuumL2) x=0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx _
    exact hx
  have hU1 := (hComp 0 hZero hUnit).1
  refine ⟨hU1,?_⟩
  intro g hg hg0
  let f := hg.toLp g
  have hSupp : ∀ᵐ x : R3,continuumMomentRay θ₀ ‖x‖≠continuumMomentRay θ₁ ‖x‖ → f x=0 := by
    filter_upwards [hg.coeFn_toLp] with x hx hn
    rw [hx]
    apply hg0
    intro hBall
    have hr : ‖x‖<L := by simpa [mem_ball,dist_zero_right] using hBall
    exact hn (by unfold continuumMomentRay;rw [hCommon _ hr])
  let s₀ := continuumSlopeWeightedSource θ₀ hθ₀ 1 (by norm_num) hτ₀ f
  let s₁ := continuumSlopeWeightedSource θ₁ hθ₁ 1 (by norm_num) hτ₁ f
  let v := Ring.inverse T₀ ((J none).adjoint s₀)
  let y := Ring.inverse T₁ ((J none).adjoint s₁)
  have hs₀ : (s₀:R3→ℂ)=ᵐ[volume] fun x=>continuumPhysicalSlope θ₀ ‖x‖*g x := by
    filter_upwards [continuumSlopeWeightedSource_ae θ₀ hθ₀ 1 (by norm_num) hτ₀ f,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hs₁ : (s₁:R3→ℂ)=ᵐ[volume] fun x=>continuumPhysicalSlope θ₁ ‖x‖*g x := by
    filter_upwards [continuumSlopeWeightedSource_ae θ₁ hθ₁ 1 (by norm_num) hτ₁ f,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hv := continuumGenerator_weak T₀ hUnit θ₀ g s₀ hs₀
  have hy := continuumGenerator_weak T₁ hU1 θ₁ g s₁ hs₁
  obtain ⟨hS0,hS0N⟩ := continuumThresholdCompactSource_norm g (fun _=>0) L hL hg continuous_const hg0 (by simp)
  obtain ⟨hSμ,hSμN⟩ := continuumThresholdCompactSource_norm g μ L hL hg hμ.continuous hg0 hμflat
  obtain ⟨hK0,hM0,hX0⟩ := hPrevEst v g hS0 hv
  obtain ⟨hKμ,hMμ,hXμ⟩ := hNewEst y g hSμ hy
  have hInv0 : MemLp (continuumInverseRadiusMass (J none v)) 2 volume := by
    rw [←continuumWeightedSourceLeft_zero]
    exact continuumWeightedSourceLeft_memLp J (fun _=>0) ρ hρ.le contDiff_const v hM0
  have hInv0B : ‖hInv0.toLp _‖≤Cprev*Real.sqrt L*‖hg.toLp _‖ := by
    have h := continuumThresholdWeightedMass_le_X J (fun _=>0) ρ hρ.le contDiff_const v hK0 hM0
    change ‖(continuumWeightedSourceLeft_memLp J (fun _=>0) ρ hρ.le contDiff_const v hM0).toLp _‖≤_ at h
    rw [Lp.norm_toLp,continuumWeightedSourceLeft_zero] at h
    rw [Lp.norm_toLp]
    exact h.trans (hX0.trans (by have h' := mul_le_mul_of_nonneg_left hS0N hPrev;nlinarith only [h']))
  have hAE : ∀ᵐ x : R3,x∈ball (0:R3) L → J none y x=J none v x := by
    filter_upwards [(hComp f hSupp hUnit).2] with x hx hxB
    have hr : ‖x‖<L := by simpa [mem_ball,dist_zero_right] using hxB
    exact (hx (by unfold continuumMomentRay;rw [hCommon _ hr])).symm
  have hMatch := continuumBallMultiplier_eq_of_ae L (J none y) (J none v) hAE
  obtain ⟨hyInv,hyRad,hyI,hyR⟩ := continuumThresholdComparisonBound J μ hμ hμp L C₁ Cprev Cμ ρ hL hC₁ hPrev hCμ hρ.le
    hμB v y g hg hSμ hSμN hInv0 hInv0B hMatch hKμ hMμ hXμ
  exact ⟨y,hyInv,hyRad,hy,hyI,hyR⟩

theorem continuumMovingBallMass_le (v : ContinuumPhysicalH1) (R Eabs : ℝ)
    (hR : 0 ≤ R) (hE : 0 ≤ Eabs)
    (hKI : Integrable (continuumWeightedKineticDensity continuumPhysicalH1Jet (fun _=>0) v))
    (hMI : Integrable (continuumWeightedMassDensity continuumPhysicalH1Jet (fun _=>0) Eabs v)) :
    l2NormOn (ball (0:R3) R) (continuumPhysicalH1Jet none v) ≤
      Real.sqrt R*continuumWeightedXNorm continuumPhysicalH1Jet (fun _=>0) Eabs v := by
  let J := continuumPhysicalH1Jet
  let f := J none v
  let ν : ℝ→ℝ := fun _=>0
  have hF := continuumWeightedSourceLeft_memLp J ν Eabs hE contDiff_const v hMI
  have hX := continuumThresholdWeightedMass_le_X J ν Eabs hE contDiff_const v hKI hMI
  have hInv : MemLp (continuumInverseRadiusMass f) 2 volume := continuumWeightedSourceLeft_zero J v ▸ hF
  have hEq : ‖hInv.toLp _‖=‖hF.toLp _‖ := by rw [Lp.norm_toLp,Lp.norm_toLp,continuumWeightedSourceLeft_zero]
  have hB := continuumThresholdBallMass_le f R hR ((Lp.memLp f).restrict _) hInv
  rw [hEq] at hB
  rw [show l2NormOn (ball (0:R3) R) f=Real.sqrt (∫ x in ball (0:R3) R,‖f x‖^2) by
    rw [←l2NormOn_sq ((Lp.memLp f).restrict (ball 0 R)),Real.sqrt_sq (l2NormOn_nonneg _ _)]]
  exact hB.trans (mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _))

end MolecularGround
