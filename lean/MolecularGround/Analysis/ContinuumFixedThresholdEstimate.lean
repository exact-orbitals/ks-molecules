module
public import MolecularGround.Analysis.ContinuumFixedThresholdProfiles
public import MolecularGround.Analysis.ContinuumPhysicalH1
public import MolecularGround.Analysis.ContinuumBasicEstimateUnbounded
public import MolecularGround.Analysis.ContinuumPolynomialWeightChoice
public import MolecularGround.Analysis.ContinuumContourImaginaryRay
public import MolecularGround.Analysis.ContinuumThresholdEnergyAlgebra
public import MolecularGround.Analysis.ContinuumSharedSlope
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

/-- A fixed first contour and its polynomial test weight: both exterior
estimates have a common constant on the full narrower energy sector. -/
def ContinuumThresholdWeight (L ε : ℝ) (ν : ℝ → ℝ) : Prop :=
    ContDiff ℝ ∞ ν ∧ (∀ r<L,ν r=0) ∧ (∀ r<L,deriv ν r=0) ∧ (∀ r,0≤ν r) ∧
        (∀ r,|deriv ν r|≤ε) ∧ ∀ r≥L, |deriv ν r| * Real.sqrt r≤ε

theorem Molecule.continuumFixedThresholdEstimate_general (mol : Molecule) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 1≤R) (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (M : ℝ) (hM : 0≤M) (hMd : ∀ r,|deriv Real.smoothTransition r|≤M) :
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let δ := 24*η
    ∃ L μ C ε, 0<ε ∧  0<η ∧ 12*η<δ ∧ δ<Real.pi/16 ∧ 2*R<L ∧ 0<C ∧
      ContDiff ℝ ∞ μ ∧ (∀ r,0≤μ r) ∧ (∀ r≥0,Real.exp (μ r)≤1+r) ∧
      (∀ r≥0,r*Real.exp (-μ r)≤2*L) ∧ ContinuumThresholdWeight L ε μ ∧
      let θ := continuumFixedThresholdAngle R η
      let J := continuumPhysicalH1Jet
      ∃ hθ : ContDiff ℝ ∞ θ, ∃ hτ : ∀ r,|r*deriv θ r|≤1,
      (∀ r,|θ r|≤1) ∧ (∀ r≤R,θ r=0) ∧ (∀ r≥2*R,θ r=4*η) ∧
      let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
      let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ
      ∀ (ν : ℝ→ℝ), ContinuumThresholdWeight L ε ν → ∀ (ρ α : ℝ), 0≤ρ → ρ≤1 →
        4*η≤8*η+α → 8*η+α≤Real.pi-4*η →
        ∀ (v : ContinuumPhysicalH1) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight ν s) 2 volume),
        ContinuumWeakEquation J (T ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)))
          (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
        Integrable (continuumWeightedKineticDensity J ν v) ∧
        Integrable (continuumWeightedMassDensity J ν ρ v) ∧
        continuumWeightedXNorm J ν ρ v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖) := by
  intro η δ
  let Z := ∑ i,mol.charge i
  let N := ∑ i,6*mol.charge i*‖mol.position i‖
  have hZ : 0<Z := by
    unfold Z
    apply Finset.sum_pos
    · intro i hi
      exact mol.charge_pos i
    · exact ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hN0 : 0≤N := Finset.sum_nonneg fun i _=>by have hh := mol.charge_pos i;positivity
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hη : 0<η := lt_min (by positivity) (by positivity)
  have hηπ : η≤Real.pi/1000 := min_le_left _ _
  have hηM : η≤1/(16*(M+1)) := min_le_right _ _
  have hδ : 12*η<δ := by unfold δ;linarith
  have hδ' : δ<Real.pi/16 := by unfold δ;linarith [Real.pi_pos]
  have hRamp : 8*η*M≤1 := by
    have h := (le_div_iff₀ (by positivity : 0<16*(M+1))).1 hηM
    nlinarith only [h,hη.le]
  have hsin : 0<Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos])
  have hsin2 : 0<Real.sin (2*η) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let c := min (1/2) (Real.sin (2*η))
  let a := min (c/4) (min (Real.sin η/8) (Real.sin η*Z/4))
  have hc : 0<c := lt_min (by norm_num) hsin2
  have ha : 0<a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hac : a≤c/4 := min_le_left _ _
  have hc₁ : c≤1/2 := min_le_left _ _
  have hc₂ : c≤Real.sin (2*η) := min_le_right _ _
  have haη : a≤Real.sin η/8 := (min_le_right _ _).trans (min_le_left _ _)
  have haZ : a≤Real.sin η*Z/4 := (min_le_right _ _).trans (min_le_right _ _)
  let ε := min 1 (min (Real.sin η/8) (Real.sin η*Z/4))
  have hε : 0<ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε≤1 := min_le_left _ _
  have hεη : ε≤Real.sin η/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεZ : ε≤Real.sin η*Z/4 := (min_le_right _ _).trans (min_le_right _ _)
  let L₀ := max (2*R+1) (4*N/(Real.sin η*Z))
  obtain ⟨L,μ,hL1,hL₀,hμ,hμflat,hμflatD,hμp,hμD,hμout,hGrow,hTail⟩ := continuumPolynomialWeight_exists L₀ ε hε
  have hL : 2*R<L := by have h := (le_max_left (2*R+1) (4*N/(Real.sin η*Z))).trans hL₀;linarith
  have hRsmall (r : ℝ) (hr : r≥L) : N/r≤Real.sin η*Z/4 := by
    have hrp : 0<r := zero_lt_one.trans_le (hL1.trans hr)
    have h := (le_max_right (2*R+1) (4*N/(Real.sin η*Z))).trans (hL₀.trans hr)
    have h' := (div_le_iff₀ (mul_pos hsin hZ)).1 h
    apply (div_le_iff₀ hrp).2
    nlinarith only [h']
  have hSmallη : (2*ε+0)/4+(ε^2+0*ε)/2≤Real.sin η/8 := by
    have h := mul_le_mul_of_nonneg_left hε1 hε.le
    nlinarith only [h,hεη]
  have hSmallZ : (2*ε+0)/4+(ε^2+0*ε)/2≤Real.sin η*Z/4 := by
    have h := mul_le_mul_of_nonneg_left hε1 hε.le
    nlinarith only [h,hεZ]
  let θ := continuumFixedThresholdAngle R η
  let τ := fun r=>r*deriv θ r
  let β := continuumFixedThresholdPhase R L η
  obtain ⟨P,hP,hθ,hβ,hτm,hθB,hτB,hFlat,hPlateau,hφflat,hφD,hMder,hIn,hReal,hOut⟩ :=
    continuumFixedThresholdProfiles R L η δ M hR0 hL hη hδ hδ' hM hMd hRamp
  let D := |P^2/(4*c)+(1+(1+1)*(Z/R+N/R^2+1))|+Cpot/a+5*a
  let C := (1+1)/(a/2)+Real.sqrt (2*D/(a/2))
  have hC : 0<C := by unfold C;positivity
  have hμAdm : ContinuumThresholdWeight L ε μ := ⟨hμ,hμflat,hμflatD,hμp,hμD,hμout⟩
  refine ⟨L,μ,C,ε,hε,hη,hδ,hδ',hL,hC,hμ,hμp,hGrow,hTail,hμAdm,hθ,hτB,hθB,hFlat,hPlateau,?_⟩
  intro hQ T ν hν ρ α hρ hρ1 hPhase1 hPhase2 v s hS hEq
  obtain ⟨hνs,hνflat,hνflatD,hνp,hνD,hνout⟩ := hν
  have hL1' : R≤L := by linarith
  have hθout (r : ℝ) (hr : r≥L) : θ r=4*η ∧ τ r=0 ∧ β r= -Real.pi/2+2*η ∧ deriv β r=0 ∧ deriv θ r=0 := hOut r hr
  exact continuumBasicEstimate_unbounded_weight continuumPhysicalH1Jet W mol hW continuumPhysicalH1Gradient
    continuumPhysicalH1Representative Cpot hCpot hWkin θ τ β ν hθ hβ hνs hτm
    R L 1 δ η ρ α a c P ε 0 ε P hR0 hL1' (by norm_num) hτB hQ hη hδ hδ' hρ hρ1
    ha hc hac hc₁ hc₂ haη haZ hνflat hνflatD hφflat hνp hε.le hP hνD hφD hMder hIn hReal
    (fun r hr=>by rw [(hθout r hr).1]) (fun r hr=>by rw [(hθout r hr).1];linarith [Real.pi_pos])
    (fun r hr=>by rw [(hθout r hr).2.1]) (fun r hr=>by rw [(hθout r hr).2.1];exact hη.le)
    (fun r hr=>(hθout r hr).2.2.1) (fun r hr=>(hθout r hr).2.2.2.1) hRsmall
    (fun r hr=>Or.inl (by rw [(hθout r hr).1];constructor <;> linarith))
    hε.le (by norm_num) hνout (fun r hr=>by rw [(hθout r hr).2.2.2.2,abs_zero,zero_mul])
    hSmallη hSmallZ v s hS hEq

theorem Molecule.continuumFixedThresholdEstimate_common (mol : Molecule) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 1≤R) (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (M : ℝ) (hM : 0≤M) (hMd : ∀ r,|deriv Real.smoothTransition r|≤M) :
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let δ := 24*η
    ∃ L μ C, 0<η ∧ 12*η<δ ∧ δ<Real.pi/16 ∧ 2*R<L ∧ 0<C ∧
      ContDiff ℝ ∞ μ ∧ (∀ r,0≤μ r) ∧ (∀ r≥0,Real.exp (μ r)≤1+r) ∧
      (∀ r≥0,r*Real.exp (-μ r)≤2*L) ∧
      let θ := continuumFixedThresholdAngle R η
      let J := continuumPhysicalH1Jet
      ∃ hθ : ContDiff ℝ ∞ θ, ∃ hτ : ∀ r,|r*deriv θ r|≤1,
      (∀ r,|θ r|≤1) ∧ (∀ r≤R,θ r=0) ∧ (∀ r≥2*R,θ r=4*η) ∧
      let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
      let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ
      ∀ (ν : ℝ→ℝ), (ν=(fun _=>0) ∨ ν=μ) → ∀ (ρ α : ℝ), 0≤ρ → ρ≤1 →
        4*η≤8*η+α → 8*η+α≤Real.pi-4*η →
        ∀ (v : ContinuumPhysicalH1) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight ν s) 2 volume),
        ContinuumWeakEquation J (T ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)))
          (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
        Integrable (continuumWeightedKineticDensity J ν v) ∧
        Integrable (continuumWeightedMassDensity J ν ρ v) ∧
        continuumWeightedXNorm J ν ρ v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖) := by
  intro η δ
  obtain ⟨L,μ,C,ε,hε,hη,hδ,hδ',hL,hC,hμ,hμp,hGrow,hTail,hAdm,hθ,hτ,hθB,hFlat,hPlateau,hEst⟩ :=
    mol.continuumFixedThresholdEstimate_general hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  refine ⟨L,μ,C,hη,hδ,hδ',hL,hC,hμ,hμp,hGrow,hTail,hθ,hτ,hθB,hFlat,hPlateau,?_⟩
  intro hQ T ν hν
  apply hEst ν
  rcases hν with h|h
  · rw [h]
    exact ⟨contDiff_const,by simp,by simp,by simp,by simpa using hε.le,by intro r hr;simpa using hε.le⟩
  · rwa [h]

end MolecularGround
