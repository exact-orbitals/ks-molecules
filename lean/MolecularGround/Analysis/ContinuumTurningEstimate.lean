module
public import MolecularGround.Analysis.ContinuumTurningProfile
public import MolecularGround.Analysis.ContinuumFixedThresholdEstimate
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform weighted estimates for the later contours. The turn can be
moved arbitrarily far out, keeping the constants and common inner ball fixed. -/
theorem Molecule.continuumTurningEstimate (mol : Molecule) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R η δ : ℝ) (hR : 1≤R) (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16)
    (hBase : ∀ r,|r*deriv (continuumFixedThresholdAngle R η) r|≤1) :
    ∃ L Lμ S₀ w μ C ε₁, 2*R<L ∧ L≤Lμ ∧ L≤S₀ ∧ 0<w ∧ 0<C ∧ 0<ε₁ ∧
      ContDiff ℝ ∞ μ ∧ (∀ r<L,μ r=0) ∧ (∀ r,0≤μ r) ∧ (∀ r≥0,Real.exp (μ r)≤1+r) ∧
      (∀ r≥0,r*Real.exp (-μ r)≤2*Lμ) ∧
      ∀ a S : ℝ,4*η≤a → a≤Real.pi/2+δ → S₀≤S →
      let θ := continuumTurningAngle R η S w a
      let J := continuumPhysicalH1Jet
      ∃ hθ : ContDiff ℝ ∞ θ, ∃ hτ : ∀ r,|r*deriv θ r|≤1,
      (∀ r,0≤θ r ∧ θ r≤a) ∧ (∀ r≤R,θ r=0) ∧
      (∀ r≤S,θ r=continuumFixedThresholdAngle R η r) ∧
      (∀ r≥S*Real.exp w,θ r=a) ∧
      let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
      let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ
      ∀ (ν : ℝ→ℝ), (ν=(fun _=>0) ∨ ν=μ) → ∀ (ρ α : ℝ),0≤ρ → ρ≤1 →
        ρ*(S*Real.exp w)≤ε₁ → 4*η≤2*a+α → 2*a+α≤Real.pi-4*η →
        ∀ (v : ContinuumPhysicalH1) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight ν s) 2 volume),
        ContinuumWeakEquation J (T ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
        Integrable (continuumWeightedKineticDensity J ν v) ∧
        Integrable (continuumWeightedMassDensity J ν ρ v) ∧
        continuumWeightedXNorm J ν ρ v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖) := by
  let Z := ∑ i,mol.charge i
  let N := ∑ i,6*mol.charge i*‖mol.position i‖
  have hZ : 0<Z := by
    unfold Z
    apply Finset.sum_pos
    · intro i hi;exact mol.charge_pos i
    · exact ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hN0 : 0≤N := Finset.sum_nonneg fun i _=>by have hh := mol.charge_pos i;positivity
  have hR0 : 0<R := zero_lt_one.trans_le hR
  obtain ⟨M,hM,hMd⟩ := smoothTransition_deriv_bound
  have hsin : 0<Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos])
  have hsin2 : 0<Real.sin (2*η) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let c := min (1/2) (Real.sin (2*η))
  let b := min (c/4) (min (Real.sin η/8) (Real.sin η*Z/4))
  have hc : 0<c := lt_min (by norm_num) hsin2
  have hb : 0<b := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hbc : b≤c/4 := min_le_left _ _
  have hc₁ : c≤1/2 := min_le_left _ _
  have hc₂ : c≤Real.sin (2*η) := min_le_right _ _
  have hbη : b≤Real.sin η/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hbZ : b≤Real.sin η*Z/4 := (min_le_right _ _).trans (min_le_right _ _)
  let ε := min 1 (min (Real.sin η/16) (Real.sin η*Z/8))
  let ε₁ := Real.sin η*Z/8
  have hε : 0<ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε≤1 := min_le_left _ _
  have hεη : ε≤Real.sin η/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hεZ : ε≤Real.sin η*Z/8 := (min_le_right _ _).trans (min_le_right _ _)
  let L := max (2*R+1) (4*N/(Real.sin η*Z))
  have hL : 2*R<L := by have h := le_max_left (2*R+1) (4*N/(Real.sin η*Z));change 2*R+1≤L at h;linarith
  have hRsmall (r : ℝ) (hr : r≥L) : N/r≤Real.sin η*Z/4 := by
    have hrp : 0<r := (by linarith : 0<L).trans_le hr
    have h := (le_max_right (2*R+1) (4*N/(Real.sin η*Z))).trans hr
    have h' := (div_le_iff₀ (mul_pos hsin hZ)).1 h
    apply (div_le_iff₀ hrp).2
    nlinarith only [h']
  obtain ⟨Lμ,μ,hLμ1,hLμ,hμ,hμflat,hμflatD,hμp,hμD,hμout,hGrow,hTail⟩ := continuumPolynomialWeight_exists L ε hε
  let S₀ := max L ((η/ε)^2)
  have hS₀ : L≤S₀ := le_max_left _ _
  let w := 1+(Real.pi/2+δ-4*η)*M/η
  have hMax : 0≤Real.pi/2+δ-4*η := by linarith [Real.pi_pos]
  have hw : 0<w := by unfold w;positivity
  have hSmallη : (2*ε+ε)/4+(ε^2+ε*ε)/2≤Real.sin η/8 := by
    have h := mul_le_mul_of_nonneg_left hε1 hε.le
    nlinarith only [h,hεη,hε.le]
  have hSmallZ : (2*ε+ε)/4+(ε^2+ε*ε)/2≤Real.sin η*Z/4 := by
    have h := mul_le_mul_of_nonneg_left hε1 hε.le
    nlinarith only [h,hεZ,hε.le]
  let P := 1/R+|-Real.pi/2+2*η| * M/(L-2*R)
  let D := |P^2/(4*c)+(1+(1+1)*(Z/R+N/R^2+1))|+Cpot/b+5*b
  let C := (1+1)/(b/2)+Real.sqrt (2*D/(b/2))
  have hC : 0<C := by unfold C;positivity
  refine ⟨L,Lμ,S₀,w,μ,C,ε₁,hL,hLμ,hS₀,hw,hC,by positivity,hμ,fun r hr=>hμflat r (hr.trans_le hLμ),hμp,hGrow,hTail,?_⟩
  intro a S ha ha' hS
  have hSL : L≤S := hS₀.trans hS
  have hSpos : 0<S := (by linarith : 0<L).trans_le hSL
  have hOuter : (a-4*η)*M/w≤η := by
    apply (div_le_iff₀ hw).2
    have h := mul_le_mul_of_nonneg_right (by linarith : a-4*η≤Real.pi/2+δ-4*η) hM
    have he : η*w=η+(Real.pi/2+δ-4*η)*M := by unfold w;field_simp
    rw [he];linarith
  have hσ : η/Real.sqrt S≤ε := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hSpos)).2
    have h := Real.le_sqrt_of_sq_le ((le_max_right L ((η/ε)^2)).trans hS)
    have h' := (div_le_iff₀ hε).1 h
    nlinarith only [h']
  let θ := continuumTurningAngle R η S w a
  let τ := fun r=>r*deriv θ r
  let β := continuumFixedThresholdPhase R L η
  obtain ⟨hP,hθ,hβ,hτm,hθRange,hτB,hFlat,hCommon,hPlateau,hφflat,hφD,hMder,hIn,hReal,hOut⟩ :=
    continuumTurningProfiles R L S w η δ a ε M hR0 hL hSL hw hη hδ hδ' ha ha' hM hMd hOuter hσ hBase
  refine ⟨hθ,hτB,hθRange,hFlat,hCommon,hPlateau,?_⟩
  intro hQ T ν hν ρ α hρ hρ1 hρA hα hα' v s hS' hEq
  have hνs : ContDiff ℝ ∞ ν := by
    rcases hν with h|h
    · rw [h];exact contDiff_const
    · rwa [h]
  have hνflat (r : ℝ) (hr : r<L) : ν r=0 := by
    rcases hν with h|h
    · rw [h]
    · rw [h,hμflat r (hr.trans_le hLμ)]
  have hνflatD (r : ℝ) (hr : r<L) : deriv ν r=0 := by
    rcases hν with h|h
    · rw [h,deriv_const]
    · rw [h,hμflatD r (hr.trans_le hLμ)]
  have hνp (r : ℝ) : 0≤ν r := by
    rcases hν with h|h
    · simp [h]
    · rw [h];exact hμp r
  have hνD (r : ℝ) : |deriv ν r|≤ε := by
    rcases hν with h|h
    · rw [h,deriv_const,abs_zero];exact hε.le
    · rw [h];exact hμD r
  have hνout (r : ℝ) (hr : r≥L) : |deriv ν r| * Real.sqrt r≤ε := by
    rcases hν with h|h
    · rw [h,deriv_const,abs_zero,zero_mul];exact hε.le
    · rw [h]
      by_cases hrμ : r≥Lμ
      · exact hμout r hrμ
      · rw [hμflatD r (lt_of_not_ge hrμ),abs_zero,zero_mul];exact hε.le
  have hL1' : R≤L := by linarith
  have hθout (r : ℝ) (hr : r≥L) : 4*η≤θ r ∧ θ r≤Real.pi/2+δ ∧ 0≤τ r ∧ τ r≤η ∧
      β r= -Real.pi/2+2*η ∧ deriv β r=0 ∧ |deriv θ r| * Real.sqrt r≤ε := hOut r hr
  have hPhase (r : ℝ) (hr : r≥L) :
      (4*η≤2*θ r+α ∧ 2*θ r+α≤Real.pi-4*η) ∨ ρ*r≤Real.sin η*Z/8 := by
    by_cases hrA : S*Real.exp w≤r
    · have hθr : θ r=a := hPlateau r hrA
      rw [hθr]
      exact Or.inl ⟨hα,hα'⟩
    · exact Or.inr ((mul_le_mul_of_nonneg_left (le_of_not_ge hrA) hρ).trans hρA)
  exact continuumBasicEstimate_unbounded_weight continuumPhysicalH1Jet W mol hW continuumPhysicalH1Gradient
    continuumPhysicalH1Representative Cpot hCpot hWkin θ τ β ν hθ hβ hνs hτm
    R L 1 δ η ρ α b c P ε ε ε P hR0 hL1' (by norm_num) hτB hQ hη hδ hδ' hρ hρ1
    hb hc hbc hc₁ hc₂ hbη hbZ hνflat hνflatD hφflat hνp hε.le hP hνD hφD hMder hIn hReal
    (fun r hr=>(hθout r hr).1) (fun r hr=>(hθout r hr).2.1)
    (fun r hr=>(hθout r hr).2.2.1) (fun r hr=>(hθout r hr).2.2.2.1)
    (fun r hr=>(hθout r hr).2.2.2.2.1) (fun r hr=>(hθout r hr).2.2.2.2.2.1) hRsmall hPhase
    hε.le hε.le hνout (fun r hr=>(hθout r hr).2.2.2.2.2.2) hSmallη hSmallZ v s hS' hEq

end MolecularGround
