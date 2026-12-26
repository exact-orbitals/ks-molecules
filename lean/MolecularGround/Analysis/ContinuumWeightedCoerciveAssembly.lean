module

public import MolecularGround.Analysis.ContinuumWeightedInteriorIntegral
public import MolecularGround.Analysis.ContinuumWeightedKineticNorm

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def continuumWeightedMassDensity (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ : ℝ→ℝ) (Eabs : ℝ) (v : H) (x : R3) : ℝ :=
  let V := (Real.exp (μ ‖x‖):ℂ)*J none v x
  ‖V‖^2/‖x‖+Eabs*‖V‖^2

theorem continuumWeightedKineticDensity_nonneg
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (μ : ℝ→ℝ) (v : H) (x : R3) (hx : x≠0) :
    0≤continuumWeightedKineticDensity J μ v x := by
  have ha := continuumWeightedAngularSq_nonneg ‖x‖ (Real.exp (μ ‖x‖)) (continuumDirection x)
    (fun i => J i v x) (continuumDirection_sum_sq x hx)
  unfold continuumWeightedKineticDensity
  dsimp only
  positivity

theorem continuumWeightedMassDensity_nonneg
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (μ : ℝ→ℝ) (Eabs : ℝ) (hE : 0≤Eabs) (v : H) (x : R3) :
    0≤continuumWeightedMassDensity J μ Eabs v x := by
  unfold continuumWeightedMassDensity
  dsimp only
  positivity

theorem continuumWeightedMassDensity_aemeasurable
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (μ : ℝ→ℝ) (Eabs : ℝ) (hm : ContDiff ℝ ∞ μ) (v : H) :
    AEMeasurable (continuumWeightedMassDensity J μ Eabs v) volume := by
  have hJ : AEMeasurable (fun x => J none v x) volume := (Lp.memLp (J none v)).aestronglyMeasurable.aemeasurable
  have hμ : Measurable μ := hm.continuous.measurable
  unfold continuumWeightedMassDensity
  dsimp only
  fun_prop

/-- Match real-inner kinetic lower integral to the exact weighted global
kinetic density where the weight is identically one. -/
theorem continuumInteriorKineticLower_dominates
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (μ : ℝ→ℝ) (c a : ℝ)
    (ha : a≤c/4) (hc : 0≤c) (v : H) (x : R3) (hx : x≠0)
    (hμ : μ ‖x‖=0) (hμ' : deriv μ ‖x‖=0) :
    a*continuumWeightedKineticDensity J μ v x≤continuumInteriorKineticLower J c v x := by
  unfold continuumWeightedKineticDensity continuumInteriorKineticLower
  dsimp only
  rw [hμ,Real.exp_zero,hμ']
  have hA := continuumWeightedAngularSq_nonneg ‖x‖ 1 (continuumDirection x)
    (fun i => J i v x) (continuumDirection_sum_sq x hx)
  have hr := mul_le_mul_of_nonneg_right ha
    (sq_nonneg ‖continuumWeightedReducedDerivative 1 ‖x‖ 0 (continuumDirection x) (fun i => J i v x)‖)
  have hAng := mul_le_mul_of_nonneg_right (show a≤c/2 by linarith) (div_nonneg hA (sq_nonneg ‖x‖))
  rw [show continuumWeightedAngularSq ‖x‖ 1 (continuumDirection x) (fun i => J i v x)/(2*‖x‖^2)=
    continuumWeightedAngularSq ‖x‖ 1 (continuumDirection x) (fun i => J i v x)/‖x‖^2/2 by ring]
  nlinarith only [hr,hAng]

theorem continuumExteriorLower_dominates
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (μ : ℝ→ℝ) (η Eabs a : ℝ)
    (ha : a≤Real.sin η/8) (haZ : a≤Real.sin η*(∑ i,mol.charge i)/4)
    (hη : 0≤η) (hη' : η≤Real.pi) (hE : 0≤Eabs) (v : H) (x : R3) (hx : x≠0) :
    a*(continuumWeightedKineticDensity J μ v x+continuumWeightedMassDensity J μ Eabs v x)≤
      continuumWeightedExteriorLower J mol η Eabs μ v x := by
  let r := ‖x‖
  let m := Real.exp (μ r)
  let dir := continuumDirection x
  let jet := fun i => J i v x
  let D := continuumWeightedReducedDerivative m r (deriv μ r) dir jet
  let V := (m:ℂ)*jet none
  let A := continuumWeightedAngularSq r m dir jet
  let Z := ∑ i,mol.charge i
  have hA : 0≤A := continuumWeightedAngularSq_nonneg r m dir jet (continuumDirection_sum_sq x hx)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hη hη'
  have hr := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖D‖)
  have hang := mul_le_mul_of_nonneg_right (show a≤Real.sin η/4 by linarith) (div_nonneg hA (sq_nonneg r))
  have hatt := mul_le_mul_of_nonneg_right haZ (div_nonneg (sq_nonneg ‖V‖) (norm_nonneg x))
  have hEn := mul_le_mul_of_nonneg_right (show a≤Real.sin η/2 by linarith) (mul_nonneg hE (sq_nonneg ‖V‖))
  change a*(‖D‖^2+A/r^2+(‖V‖^2/r+Eabs*‖V‖^2))≤
    Real.sin η/8*‖D‖^2+Real.sin η/2*(A/(2*r^2))+Real.sin η*Z/4*(‖V‖^2/r)+
      Real.sin η/2*(Eabs*‖V‖^2)
  rw [show A/(2*r^2)=A/r^2/2 by ring]
  change a*(‖V‖^2/r)≤(Real.sin η*Z/4)*(‖V‖^2/r) at hatt
  nlinarith only [hr,hang,hatt,hEn]

end MolecularGround

