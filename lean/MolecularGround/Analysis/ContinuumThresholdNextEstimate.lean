module
public import MolecularGround.Analysis.ContinuumThresholdCommonComparison
public import MolecularGround.Analysis.ContinuumFirstContourThreshold
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumThresholdNextEstimate (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ₀ θ₁ : ℝ→ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (R A₀ A₁ d B θend₀ θend₁ α₀ α θmin L : ℝ) (hR : 0<R) (hRA₀ : R≤A₀) (hRA₁ : R≤A₁)
    (hd : 0<d) (hB : 1≤B) (hdB : d*B≤1/4) (hL : 0≤L) (hθmin : 0<θmin)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hleft₀ : ∀ r≤R,θ₀ r=0) (hleft₁ : ∀ r≤R,θ₁ r=0)
    (hright₀ : ∀ r≥A₀,θ₀ r=θend₀) (hright₁ : ∀ r≥A₁,θ₁ r=θend₁)
    (hθB₀ : ∀ r,|θ₀ r|≤B) (hθB₁ : ∀ r,|θ₁ r|≤B)
    (hτ₀ : ∀ r,|r*deriv θ₀ r|≤1) (hτ₁ : ∀ r,|r*deriv θ₁ r|≤1)
    (hα₀ : 0<α₀) (hα₀' : α₀<Real.pi)
    (hα₁ : θmin≤2*θend₀+α) (hα₁' : 2*θend₀+α≤Real.pi-θmin)
    (hα₂ : θmin≤2*θend₁+α) (hα₂' : 2*θend₁+α≤Real.pi-θmin)
    (hangle : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (hCommon : ∀ r<L,θ₀ r=θ₁ r)
    (μ : ℝ→ℝ) (hμ : ContDiff ℝ ∞ μ) (hμp : ∀ r,0≤μ r)
    (hμflat : ∀ r<L,μ r=0)
    (Cprev C₁ Cμ κprev κnew : ℝ) (hPrev : 0≤Cprev) (hC₁ : 0<C₁) (hCμ : 0≤Cμ)
    (hκprev : 0<κprev) (hκnew : 0<κnew)
    (hμB : ∀ r≥0,r*Real.exp (-μ r)≤Cμ) :
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T₀ := fun E=>mol.continuumContourOperator W θ₀ hθ₀ E R 1 hR (by norm_num) hQ hτ₀
    let T₁ := fun E=>mol.continuumContourOperator W θ₁ hθ₁ E R 1 hR (by norm_num) hQ hτ₁
    let J := continuumPhysicalH1Jet
    (∀ ρ α : ℝ, 0<ρ → ρ≤κprev → θmin≤2*θend₀+α → 2*θend₀+α≤Real.pi-θmin →
      let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
      IsUnit (T₀ E) ∧
      ∀ (v : ContinuumPhysicalH1) (g : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight (fun _=>0) g) 2 volume),
      ContinuumWeakEquation J (T₀ E) (fun x=>continuumPhysicalSlope θ₀ ‖x‖) v g →
      Integrable (continuumWeightedKineticDensity J (fun _=>0) v) ∧
      Integrable (continuumWeightedMassDensity J (fun _=>0) ρ v) ∧
      continuumWeightedXNorm J (fun _=>0) ρ v≤Cprev*‖hS.toLp _‖) →
    (∀ ν : ℝ→ℝ,(ν=(fun _=>0) ∨ ν=μ) → ∀ ρ α : ℝ, 0<ρ → ρ≤κnew →
      θmin≤2*θend₁+α → 2*θend₁+α≤Real.pi-θmin →
      ∀ (v : ContinuumPhysicalH1) (g : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight ν g) 2 volume),
      ContinuumWeakEquation J (T₁ ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) (fun x=>continuumPhysicalSlope θ₁ ‖x‖) v g →
      Integrable (continuumWeightedKineticDensity J ν v) ∧ Integrable (continuumWeightedMassDensity J ν ρ v) ∧
      continuumWeightedXNorm J ν ρ v≤C₁*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖)) →
    ∃ κ K,0<κ ∧ 0<K ∧ ∀ ρ α : ℝ,0<ρ → ρ≤κ → θmin≤2*θend₁+α → 2*θend₁+α≤Real.pi-θmin →
      let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
      IsUnit (T₁ E) ∧
      ∀ (v : ContinuumPhysicalH1) (g : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight (fun _=>0) g) 2 volume),
      ContinuumWeakEquation J (T₁ E) (fun x=>continuumPhysicalSlope θ₁ ‖x‖) v g →
      Integrable (continuumWeightedKineticDensity J (fun _=>0) v) ∧
      Integrable (continuumWeightedMassDensity J (fun _=>0) ρ v) ∧
      continuumWeightedXNorm J (fun _=>0) ρ v≤K*‖hS.toLp _‖ := by
  intro hQ T₀ T₁ J hPrevEst hNewEst
  let K := max 1 Cμ*C₁*Real.sqrt L*(1+Cprev*Real.sqrt L)
  have hK : 0≤K := by unfold K;positivity
  let κ := min (min κprev κnew) (1/(1+8*C₁*K))
  have hκ : 0<κ := lt_min (lt_min hκprev hκnew) (by positivity)
  have hpκ : κ≤κprev := (min_le_left _ _).trans (min_le_left _ _)
  have hnκ : κ≤κnew := (min_le_left _ _).trans (min_le_right _ _)
  have hsκ : 8*C₁*K*κ≤1 := by
    have h := (le_div_iff₀ (by positivity : 0<1+8*C₁*K)).1 (min_le_right (min κprev κnew) (1/(1+8*C₁*K)))
    change κ*(1+8*C₁*K)≤1 at h
    nlinarith only [h,hκ.le]
  let F := (κ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
  have hF : ‖F‖=κ := continuumEnergy_modulus κ α hκ.le
  have hPrevF := hPrevEst κ α hκ hpκ hα₁ hα₁'
  have hNewF v g hS hv := hNewEst μ (Or.inr rfl) κ α hκ hnκ hα₂ hα₂' v g hS hv
  have hComp := mol.continuumThresholdCommonComparison hLC W Cpot hCpot hW hWkin θ₀ θ₁ hθ₀ hθ₁ R A₀ A₁ d B
    θend₀ θend₁ α₀ α κ L hR hRA₀ hRA₁ hd hB hdB hκ hL hN hleft₀ hleft₁ hright₀ hright₁ hθB₀ hθB₁ hτ₀ hτ₁
    hα₀ hα₀' (hθmin.trans_le hα₁) (hα₁'.trans_lt (by linarith)) (hθmin.trans_le hα₂) (hα₂'.trans_lt (by linarith))
    hangle hCommon μ hμ hμp hμflat Cprev C₁ Cμ hPrev hC₁.le hCμ hμB hPrevF.1 hPrevF.2 hNewF
  have hReal (r : ℝ) (hr : r<R) : θ₁ r=0 ∧ r*deriv θ₁ r=0 := by
    rw [hleft₁ r hr.le,continuumDeriv_flat_left θ₁ hθ₁ R 0 r hleft₁ hr.le,mul_zero]
    exact ⟨rfl,rfl⟩
  let D := 2*C₁*(1+2*K)
  have hD : 0<D := by unfold D;positivity
  refine ⟨κ,D,hκ,hD,?_⟩
  intro ρ β hρ hρK hβ hβ' E
  have hEN : ‖E‖=ρ := continuumEnergy_modulus ρ β hρ.le
  have hBasic (v : ContinuumPhysicalH1) (g : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight (fun _=>0) g) 2 volume)
      (hv : ContinuumWeakEquation J (T₁ E) (fun x=>continuumPhysicalSlope θ₁ ‖x‖) v g) :=
    hNewEst (fun _=>0) (Or.inl rfl) ρ β hρ (hρK.trans hnκ) hβ hβ' v g hS hv
  have hBound (v : ContinuumPhysicalH1) (g : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight (fun _=>0) g) 2 volume)
      (hv : ContinuumWeakEquation J (T₁ E) (fun x=>continuumPhysicalSlope θ₁ ‖x‖) v g) :
      continuumWeightedXNorm J (fun _=>0) ρ v≤D*‖hS.toLp _‖ := by
    obtain ⟨hKI,hMI,hX⟩ := hBasic v g hS hv
    let X := continuumWeightedXNorm J (fun _=>0) ρ v
    have hsR : MemLp (continuumRadiusMass g) 2 volume := continuumWeightedSourceRight_zero g ▸ hS
    have hInv : MemLp (continuumInverseRadiusMass (J none v)) 2 volume := continuumWeightedSourceLeft_zero J v ▸
      continuumWeightedSourceLeft_memLp J (fun _=>0) ρ hρ.le contDiff_const v hMI
    have hInvX : ‖hInv.toLp _‖≤X := by
      have h := continuumThresholdWeightedMass_le_X J (fun _=>0) ρ hρ.le contDiff_const v hKI hMI
      change ‖(continuumWeightedSourceLeft_memLp J (fun _=>0) ρ hρ.le contDiff_const v hMI).toLp _‖≤X at h
      rw [Lp.norm_toLp,continuumWeightedSourceLeft_zero] at h
      rw [Lp.norm_toLp]
      exact h
    have hEqS : ‖hsR.toLp _‖=‖hS.toLp _‖ := by rw [Lp.norm_toLp,Lp.norm_toLp,continuumWeightedSourceRight_zero]
    have hBall : ‖continuumBallMultiplier L (J none v)‖=Real.sqrt (∫ x in ball (0:R3) L,‖J none v x‖^2) := by
      rw [←continuumBallMultiplier_normSq,Real.sqrt_sq (norm_nonneg _)]
    have hSmall : 4*C₁*((1+1)*K)*‖F‖≤1 := by rw [hF];nlinarith only [hsκ]
    have h := continuumThresholdDirectStep J (T₁ E) (T₁ F) θ₁ (fun r=>r*deriv θ₁ r) hθ₁.continuous.measurable
      (measurable_id.mul ((hθ₁.continuous_deriv (by simp)).measurable)) E F L 1 C₁ K (by norm_num) hτ₁ hC₁.le hK
      (by rw [hEN,hF];exact hρK) hSmall v g X (Real.sqrt_nonneg _) hsR hInv hInvX hv
      (fun y g' hy=>continuumThresholdEnergyPhysical J W mol hW continuumPhysicalH1Gradient continuumPhysicalH1Representative
        θ₁ (fun r=>r*deriv θ₁ r) hθ₁.continuous.measurable (measurable_id.mul ((hθ₁.continuous_deriv (by simp)).measurable))
        E F R 1 hR (by norm_num) hQ hτ₁ hReal v y g g' hv hy)
      (by rw [hEqS,←hBall];exact hX) hComp.2
    rw [hEqS] at h
    change X≤D*‖hS.toLp _‖
    unfold D
    simpa only [show (1:ℝ)+1=2 by norm_num] using h
  have hInj : Function.Injective (T₁ E) := by
    intro v w hvw
    apply sub_eq_zero.mp
    let z := v-w
    have hz : T₁ E z=0 := by unfold z;rw [map_sub,hvw,sub_self]
    have hS_eq : continuumWeightedSourceRight (fun _=>0) (fun _=>0)=(0:R3→ℝ) := by
      rw [continuumWeightedSourceRight_zero]
      funext x;unfold continuumRadiusMass;simp
    have hS : MemLp (continuumWeightedSourceRight (fun _=>0) (fun _=>0)) 2 volume := by rw [hS_eq];exact MemLp.zero
    have hzEq : ContinuumWeakEquation J (T₁ E) (fun x=>continuumPhysicalSlope θ₁ ‖x‖) z (fun _=>0) := by
      intro u;rw [hz,inner_zero_right];simp
    have hZero := hBound z (fun _=>0) hS hzEq
    have hNorm : ‖hS.toLp _‖=0 := by rw [Lp.norm_toLp,hS_eq,eLpNorm_zero,ENNReal.toReal_zero]
    rw [hNorm,mul_zero] at hZero
    have hMI := (hBasic z (fun _=>0) hS hzEq).2.1
    have hComponents := continuumThresholdBaseNorm_components J continuumPhysicalH1Gradient ρ hρ.le z hMI
    have hX0 : continuumWeightedXNorm J (fun _=>0) ρ z=0 := le_antisymm hZero (Real.sqrt_nonneg _)
    have h := hComponents.2
    rw [hX0,zero_pow (by norm_num : (2:ℕ)≠0)] at h
    have hsum : 0≤∑ i : Fin 3,‖J (some i) z‖^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hMass : 0≤∫ x,‖J none z x‖^2/‖x‖ := integral_nonneg fun _=>by positivity
    have hsq : ρ*‖J none z‖^2≤0 := by linarith only [h,hsum,hMass]
    have hs : ‖J none z‖^2≤0 := by
      by_contra hh
      exact (not_lt_of_ge hsq) (mul_pos hρ (lt_of_not_ge hh))
    have hJ : J none z=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))
    change z=0
    apply continuumPhysicalH1Jet_injective
    rw [map_zero]
    exact hJ
  obtain ⟨Q,Kc,hQunit,hKc,hU⟩ := mol.continuumFredholmPhysical_decomposition hLC W Cpot hCpot hW hWkin θ₁ hθ₁
    R A₁ θend₁ β ρ 1 zero_le_one hR hRA₁ hρ hQ hleft₁ hright₁ hτ₁ (hθmin.trans_le hβ) (hβ'.trans_lt (by linarith))
  refine ⟨continuum_preconditioned_injective_isUnit (T₁ E) Q Kc hQunit hKc hU hInj,?_⟩
  intro v g hS hv
  exact ⟨(hBasic v g hS hv).1,(hBasic v g hS hv).2.1,hBound v g hS hv⟩

end MolecularGround
