module

public import MolecularGround.Analysis.ContinuumWeightedHardyAbsorb
public import MolecularGround.Analysis.ContinuumWeightedFormTestIdentity

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumInnerPotentialCoefficient_bound (mol : Molecule)
    (x : R3) (r θ τ β R T : ℝ) (E : ℂ)
    (hx : x≠0) (hr : r=‖x‖) (hR : 0<R) (hRr : R≤r)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hT : 0≤T) (hτ : |τ|≤T) :
    ‖Complex.exp (((-β:ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ:ℂ))*Complex.exp ((2*θ:ℂ)*Complex.I)*
      (mol.continuumRadialPotential (continuumDirection x) (continuumContourQ r θ)-E)‖≤
    (1+T)*((∑ i,mol.charge i)/R+(∑ i,6*mol.charge i*‖mol.position i‖)/R^2+‖E‖) := by
  let Z := ∑ i,mol.charge i
  let C := ∑ i,6*mol.charge i*‖mol.position i‖
  have hrp : 0<r := hR.trans_le hRr
  have hq : ‖continuumContourQ r θ‖=r := by
    simp [continuumContourQ,Complex.norm_exp,Complex.mul_re,Complex.norm_real,Real.norm_of_nonneg hrp.le]
  have hU := mol.continuumRadialPotential_norm_bound (continuumDirection x) (continuumDirection_norm x hx)
    (continuumContourQ r θ) (by rw [hq];exact hrp) (fun i => by rw [hq];exact (hQ i).trans hRr)
  rw [hq] at hU
  have hZ : 0≤Z := Finset.sum_nonneg (fun i _ => (mol.charge_pos i).le)
  have hC : 0≤C := Finset.sum_nonneg (fun i _ => by have hh := (mol.charge_pos i).le; positivity)
  have hZr : Z/r≤Z/R := div_le_div_of_nonneg_left hZ hR hRr
  have hCr : C/r^2≤C/R^2 := div_le_div_of_nonneg_left hC (sq_pos_of_pos hR) (pow_le_pow_left₀ hR.le hRr 2)
  have hPot := norm_sub_le (mol.continuumRadialPotential (continuumDirection x) (continuumContourQ r θ)) E
  have hPot' : ‖mol.continuumRadialPotential (continuumDirection x) (continuumContourQ r θ)-E‖≤Z/R+C/R^2+‖E‖ := by
    change ‖mol.continuumRadialPotential (continuumDirection x) (continuumContourQ r θ)‖≤Z/r+C/r^2 at hU
    linarith
  have hSlope : ‖1+Complex.I*(τ:ℂ)‖≤1+T := by
    have h := norm_add_le (1:ℂ) (Complex.I*(τ:ℂ))
    simp only [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I]
  have hp : ‖Complex.exp ((2*θ:ℂ)*Complex.I)‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
  rw [hp,one_mul,mul_one]
  exact mul_le_mul hSlope hPot' (norm_nonneg _) (by positivity)

/-- The weighted contour form is coercive on `H¹` up to a localized `L²` norm, for the profiles of
the basic estimate. -/
theorem continuumWeightedBoundedForm_coercive
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2) (mol : Molecule)
    (hW : ∀ v,W v=ᵐ[volume] fun x => mol.potential x • J none v x)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3→ℂ) (g : Fin 3→R3→ℂ), HasH1Gradient f g → ∃ u : H, J none u =ᵐ[volume] f)
    (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hWkin : ∀ u,‖W u‖^2≤Cpot*∑ i : Fin 3,‖J (some i) u‖^2)
    (θ τ β μ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β) (hμs : ContDiff ℝ ∞ μ)
    (hτm : Measurable τ) (R L T δ η Eabs energyArg a c M ε σ B Mμ Pφ : ℝ)
    (hR : 0<R) (hRL : R≤L) (hT : 0≤T) (hτB : ∀ r,|τ r|≤T)
    (hQ : ∀ i,4*‖mol.position i‖+1≤R)
    (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16)
    (hE : 0≤Eabs) (hE₁ : Eabs≤1)
    (ha : 0<a) (hc : 0<c) (hac : a≤c/4) (hc₁ : c≤1/2) (hc₂ : c≤Real.sin (2*η))
    (haη : a≤Real.sin η/8) (haZ : a≤Real.sin η*(∑ i,mol.charge i)/4)
    (hμflat : ∀ r<L, μ r=0) (hμflat' : ∀ r<L, deriv μ r=0)
    (hφflat : ∀ r<R, θ r-β r=θ 0-β 0)
    (hB : ∀ r, μ r≤B) (hMμ : 0≤Mμ) (hPφ : 0≤Pφ)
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
    ∀ v : H, ∃ u : H,
      let E := (Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)
      Integrable (continuumWeightedKineticDensity J μ v) ∧
      Integrable (continuumWeightedMassDensity J μ Eabs v) ∧
      (∀ᵐ x ∂volume, star (J none u x)=Complex.exp (((θ ‖x‖-β ‖x‖:ℝ):ℂ)*Complex.I)*
        (Real.exp (μ ‖x‖):ℂ)^2*star (J none v x)) ∧
      (a/2)*((∫ x,continuumWeightedKineticDensity J μ v x)+(∫ x,continuumWeightedMassDensity J μ Eabs v x))≤
        (inner ℂ u (continuumTotalContourForm J W E
          (mol.continuumPhysicalContourCoefficients θ τ hθ.continuous.measurable hτm E R T hR hT hQ hτB) v)).re+
        (|M^2/(4*c)+(1+(1+T)*((∑ i,mol.charge i)/R+(∑ i,6*mol.charge i*‖mol.position i‖)/R^2+1))|+Cpot/a+5*a)*
          ‖continuumBallMultiplier L (J none v)‖^2 := by
  let E := (Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)
  let Z := ∑ i,mol.charge i
  let C := ∑ i,6*mol.charge i*‖mol.position i‖
  let Cinner := 1+(1+T)*(Z/R+C/R^2+1)
  have hZ : 0≤Z := Finset.sum_nonneg (fun i _ => (mol.charge_pos i).le)
  have hC : 0≤C := Finset.sum_nonneg (fun i _ => by have hh := (mol.charge_pos i).le; positivity)
  have hL := hR.trans_le hRL
  have hη' : η≤Real.pi := by linarith [Real.pi_pos]
  have hCinner : 0≤Cinner := by positivity
  have hEn : ‖E‖≤1 := by
    unfold E
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hE,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hE₁
  have hEn' : ‖E‖≤Cinner := by unfold Cinner; linarith [show 0≤(1+T)*(Z/R+C/R^2+1) by positivity]
  have hPot (x : R3) (hx : x≠0) (hr : R≤‖x‖) :
      ‖Complex.exp (((-(β ‖x‖):ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ ‖x‖:ℂ))*
       Complex.exp ((2*θ ‖x‖:ℂ)*Complex.I)*(mol.continuumRadialPotential (continuumDirection x) (continuumContourQ ‖x‖ (θ ‖x‖))-E)‖≤Cinner := by
    have h := continuumInnerPotentialCoefficient_bound mol x ‖x‖ (θ ‖x‖) (τ ‖x‖) (β ‖x‖) R T E hx rfl hR hr hQ hT (hτB _)
    exact h.trans (by unfold Cinner Z C; linarith [mul_le_mul_of_nonneg_left hEn (show 0≤1+T by linarith)])
  have hAbsorb := continuumWeightedHardyAbsorb J W mol hG Cpot hCpot hW hWkin θ τ μ β a Eabs R L (M^2/(4*c)+Cinner) ha hE hE₁ hRL hμflat
  intro v
  have hFlatμ (r : ℝ) (hr : r<R) : μ r=μ 0 := by rw [hμflat r (hr.trans_le hRL),hμflat 0 hL]
  obtain ⟨w,hw0,hwg⟩ := continuumWeightedState_exists J hG hV μ hμs R B Mμ hR hMμ hFlatμ hB hμder v
  obtain ⟨hKI,hKeq⟩ := continuumWeightedKineticDensity_integral J hG μ v w hw0 hwg
  obtain ⟨hMI,hMbound⟩ := continuumWeightedMass_inner_bound J hG μ Eabs L 1 hE (by norm_num) v w hw0
  obtain ⟨u,hDI,hForm,hTest⟩ := continuumWeightedForm_exact_integral_and_test
    J W mol hW hG hV θ τ μ β hθ hβ hμs hτm E R T hR hT hQ hτB
    R B Mμ Pφ hR hMμ hPφ hFlatμ hφflat hB hμder hφder v
  have hInner := continuumWeightedInterior_integral_of_pointwise J W mol hW hG θ τ μ β E R L c M Cinner hRL v hDI
    (fun x hx hxr => continuumWeightedPhysicalDensity_inner_lower J mol θ τ μ β E R η c M Cinner 1 v x hx hc hη.le hc₁ hc₂
      zero_le_one (by norm_num; linarith)
      (hμflat _ hxr) (hμflat' _ hxr) (hM _ hxr) (hIn _ hxr) (hReal _) hCinner hEn' (hPot x hx))
  obtain ⟨hOuterI,hOuter⟩ := continuumWeightedExterior_integral J mol θ τ μ β δ η energyArg Eabs R L ε σ v hμs hη hδ hδ' hR hRL hQ hθout hθout' hτout hτout' hβout hβout' hE hRsmall hP hε hσ hμout hθp hsmallD hsmallV hDI
  have hGlobal := continuumWeightedGlobalAssembly J mol hG θ τ μ β η Eabs R L a c (M^2/(4*c)+Cinner) E v
    ha hac hc.le hη.le hη' haη haZ hE hL hμflat hμflat' hKI hMI hDI hInner hOuterI hOuter
  have hFinal := hAbsorb E v w hw0 hwg hGlobal
  refine ⟨u,hKI,hMI,hTest,?_⟩
  rw [hForm]
  exact hFinal

end MolecularGround
