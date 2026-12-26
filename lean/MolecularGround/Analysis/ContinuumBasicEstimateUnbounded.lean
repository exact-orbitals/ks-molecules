module

public import MolecularGround.Analysis.ContinuumBasicEstimateBounded
public import MolecularGround.Analysis.ContinuumUnboundedWeightEstimate

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unbounded nonnegative smooth logarithmic weight variant, by exact
uniform bounded truncations and Fatou. H¹ input, including E=0. -/
theorem continuumBasicEstimate_unbounded_weight
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2) (mol : Molecule)
    (hW : ∀ v,W v=ᵐ[volume] fun x => mol.potential x • J none v x)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3→ℂ) (g : Fin 3→R3→ℂ), HasH1Gradient f g → ∃ u : H, J none u =ᵐ[volume] f)
    (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hWkin : ∀ u,‖W u‖^2≤Cpot*∑ i : Fin 3,‖J (some i) u‖^2)
    (θ τ β μ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β) (hμs : ContDiff ℝ ∞ μ)
    (hτm : Measurable τ) (R L T δ η Eabs energyArg a c M ε σ Mμ Pφ : ℝ)
    (hR : 0<R) (hRL : R≤L) (hT : 0≤T) (hτB : ∀ r,|τ r|≤T)
    (hQ : ∀ i,4*‖mol.position i‖+1≤R)
    (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16)
    (hE : 0≤Eabs) (hE₁ : Eabs≤1)
    (ha : 0<a) (hc : 0<c) (hac : a≤c/4) (hc₁ : c≤1/2) (hc₂ : c≤Real.sin (2*η))
    (haη : a≤Real.sin η/8) (haZ : a≤Real.sin η*(∑ i,mol.charge i)/4)
    (hμflat : ∀ r<L, μ r=0) (hμflat' : ∀ r<L, deriv μ r=0)
    (hφflat : ∀ r<R, θ r-β r=θ 0-β 0)
    (hμnonneg : ∀ r, 0≤μ r) (hMμ : 0≤Mμ) (hPφ : 0≤Pφ)
    (hμder : ∀ r, |deriv μ r|≤Mμ) (hφder : ∀ r, |deriv θ r-deriv β r|≤Pφ)
    (hM : ∀ r<L, |deriv θ r|+|deriv β r|≤M)
    (hIn : ∀ r<L, (β r=0 ∧ |τ r|≤1) ∨ (τ r=0 ∧ -Real.pi/2+2*η≤β r ∧ β r≤0))
    (hReal : ∀ r<R, θ r=0 ∧ τ r=0 ∧ β r=0 ∧ deriv θ r=0 ∧ deriv β r=0)
    (hθout : ∀ r≥L, 4*η≤θ r) (hθout' : ∀ r≥L, θ r≤Real.pi/2+δ)
    (hτout : ∀ r≥L, 0≤τ r) (hτout' : ∀ r≥L, τ r≤η)
    (hβout : ∀ r≥L, β r= -Real.pi/2+2*η) (hβout' : ∀ r≥L, deriv β r=0)
    (hRsmall : ∀ r≥L, (∑ i,6*mol.charge i*‖mol.position i‖)/r≤Real.sin η*(∑ i,mol.charge i)/4)
    (hP : ∀ r≥L, (4*η≤2*θ r+energyArg ∧ 2*θ r+energyArg≤Real.pi-4*η) ∨
      Eabs*r≤Real.sin η*(∑ i,mol.charge i)/8)
    (hε : 0≤ε) (hσ : 0≤σ)
    (hμout : ∀ r≥L, |deriv μ r| * Real.sqrt r≤ε) (hθp : ∀ r≥L, |deriv θ r| * Real.sqrt r≤σ)
    (hsmallD : (2*ε+σ)/4+(ε^2+σ*ε)/2≤Real.sin η/8)
    (hsmallV : (2*ε+σ)/4+(ε^2+σ*ε)/2≤Real.sin η*(∑ i,mol.charge i)/4) :
    ∀ (v : H) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight μ s) 2 volume),
      let E := (Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)
      (∀ u : H, inner ℂ u (continuumTotalContourForm J W E
        (mol.continuumPhysicalContourCoefficients θ τ hθ.continuous.measurable hτm E R T hR hT hQ hτB) v)=
        ∫ x,star (J none u x)*continuumContourQP (θ ‖x‖) (τ ‖x‖)*s x) →
      let D := |M^2/(4*c)+(1+(1+T)*((∑ i,mol.charge i)/R+(∑ i,6*mol.charge i*‖mol.position i‖)/R^2+1))|+Cpot/a+5*a
      Integrable (continuumWeightedKineticDensity J μ v) ∧ Integrable (continuumWeightedMassDensity J μ Eabs v) ∧
      continuumWeightedXNorm J μ Eabs v≤
        ((1+T)/(a/2)+Real.sqrt (2*D/(a/2)))*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖) := by
  intro v s hS E hEq D
  let C := (1+T)/(a/2)+Real.sqrt (2*D/(a/2))
  have hC : 0≤C := by positivity
  have hL := hR.trans_le hRL
  let ν := fun n => continuumTruncatedLogWeight μ n
  have hνs (n : ℕ) : ContDiff ℝ ∞ (ν n) := continuumTruncatedLogWeight_contDiff μ hμs hμnonneg n
  have hνflat (n : ℕ) (r : ℝ) (hr : r<L) : ν n r=0 := by
    unfold ν continuumTruncatedLogWeight
    rw [hμflat r hr]
    simp
  have hνflat' (n : ℕ) (r : ℝ) (hr : r<L) : deriv (ν n) r=0 := by
    change deriv (continuumTruncatedLogWeight μ n) r=0
    rw [continuumTruncatedLogWeight_deriv μ (hμs.differentiable (by simp)) hμnonneg n r,hμflat' r hr,zero_div]
  have hνB (n : ℕ) (r : ℝ) : ν n r≤n+1 := (continuumTruncatedLogWeight_bounds μ hμnonneg n r).2.1
  have hνder (n : ℕ) (r : ℝ) : |deriv (ν n) r|≤|deriv μ r| :=
    continuumTruncatedLogWeight_deriv_bound μ (hμs.differentiable (by simp)) hμnonneg n r
  have hνout (n : ℕ) (r : ℝ) (hr : r≥L) : |deriv (ν n) r| * Real.sqrt r≤ε :=
    (mul_le_mul_of_nonneg_right (hνder n r) (Real.sqrt_nonneg _)).trans (hμout r hr)
  have hI (n : ℕ) : Integrable (continuumWeightedKineticDensity J (ν n) v) ∧
      Integrable (continuumWeightedMassDensity J (ν n) Eabs v) := by
    have hflat (r : ℝ) (hr : r<R) : ν n r=ν n 0 := by
      rw [hνflat n r (hr.trans_le hRL),hνflat n 0 hL]
    obtain ⟨w,hw0,hwg⟩ := continuumWeightedState_exists J hG hV (ν n) (hνs n) R (n+1) Mμ hR hMμ hflat
      (hνB n) (fun r => (hνder n r).trans (hμder r)) v
    exact ⟨(continuumWeightedKineticDensity_integral J hG (ν n) v w hw0 hwg).1,
      (continuumWeightedMass_inner_bound J hG (ν n) Eabs L 1 hE (by norm_num) v w hw0).1⟩
  have hBound (n : ℕ) : continuumWeightedXNorm J (ν n) Eabs v≤C*(‖(continuumTruncatedSource_memLp μ hμs hμnonneg s hS n).toLp _‖+
      ‖continuumBallMultiplier L (J none v)‖) := by
    apply continuumBasicEstimate_bounded_weight J W mol hW hG hV Cpot hCpot hWkin θ τ β (ν n) hθ hβ (hνs n) hτm
      R L T δ η Eabs energyArg a c M ε σ (n+1) Mμ Pφ hR hRL hT hτB hQ hη hδ hδ' hE hE₁ ha hc hac hc₁ hc₂
      haη haZ (hνflat n) (hνflat' n) hφflat (hνB n) hMμ hPφ (fun r => (hνder n r).trans (hμder r)) hφder
      hM hIn hReal hθout hθout' hτout hτout' hβout hβout' hRsmall hP hε hσ (hνout n) hθp hsmallD hsmallV v s
      (continuumTruncatedSource_memLp μ hμs hμnonneg s hS n)
    exact hEq
  exact continuumUnboundedWeightEstimate J μ hμs hμnonneg Eabs hE v s L C hC hS
    (fun n => (hI n).1) (fun n => (hI n).2) hBound

end MolecularGround

