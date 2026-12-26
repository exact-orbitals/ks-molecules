module

public import MolecularGround.Analysis.ContinuumWeightedSourceNorm
public import MolecularGround.Analysis.ContinuumWeightedForm
public import MolecularGround.Analysis.ContinuumCoercivityScalarClose

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact X norm (in the Cartesian realization of reduced functions),
at a fixed energy modulus and for a bounded logarithmic test weight. -/
def continuumWeightedXNorm (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ : ℝ→ℝ) (Eabs : ℝ) (v : H) : ℝ :=
  Real.sqrt ((∫ x,continuumWeightedKineticDensity J μ v x)+(∫ x,continuumWeightedMassDensity J μ Eabs v x))

/-- The source estimate for a bounded weight, from the weak contour equation and the weighted form
inequality. The test is the one of `continuumWeightedBoundedForm_coercive`. -/
theorem continuumBoundedWeightEstimate
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (θ τ β μ : ℝ→ℝ) (s : R3→ℂ) (E : ℂ) (Eabs R T L a D : ℝ)
    (ha : 0<a) (hD : 0≤D) (hE : 0≤Eabs) (hT : 0≤T)
    (hθ : ContDiff ℝ ∞ θ) (hμ : ContDiff ℝ ∞ μ) (hτm : Measurable τ)
    (hR : 0<R) (hQ : ∀ i,4*‖mol.position i‖+1≤R)
    (hτ : ∀ r, |τ r|≤T)
    (v : H) (hS : MemLp (continuumWeightedSourceRight μ s) 2 volume)
    (hEq : ∀ u : H, inner ℂ u (continuumTotalContourForm J W E
        (mol.continuumPhysicalContourCoefficients θ τ hθ.continuous.measurable hτm E R T hR hT hQ hτ) v)=
      ∫ x,star (J none u x)*continuumContourQP (θ ‖x‖) (τ ‖x‖)*s x)
    (hForm : ∃ u : H,
      Integrable (continuumWeightedKineticDensity J μ v) ∧
      Integrable (continuumWeightedMassDensity J μ Eabs v) ∧
      (∀ᵐ x ∂volume, star (J none u x)=Complex.exp (((θ ‖x‖-β ‖x‖:ℝ):ℂ)*Complex.I)*
        (Real.exp (μ ‖x‖):ℂ)^2*star (J none v x)) ∧
      (a/2)*((∫ x,continuumWeightedKineticDensity J μ v x)+(∫ x,continuumWeightedMassDensity J μ Eabs v x))≤
        (inner ℂ u (continuumTotalContourForm J W E
          (mol.continuumPhysicalContourCoefficients θ τ hθ.continuous.measurable hτm E R T hR hT hQ hτ) v)).re+
        D*‖continuumBallMultiplier L (J none v)‖^2) :
    continuumWeightedXNorm J μ Eabs v≤
      ((1+T)/(a/2)+Real.sqrt (2*D/(a/2)))*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖) := by
  obtain ⟨u,hKI,hMI,htest,hcoer⟩ := hForm
  let X := continuumWeightedXNorm J μ Eabs v
  let S := ‖hS.toLp _‖
  let B := ‖continuumBallMultiplier L (J none v)‖
  have hKn : 0≤∫ x,continuumWeightedKineticDensity J μ v x := by
    apply integral_nonneg_of_ae
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    exact continuumWeightedKineticDensity_nonneg J μ v x (by simpa using hx)
  have hMn : 0≤∫ x,continuumWeightedMassDensity J μ Eabs v x :=
    integral_nonneg (fun x => continuumWeightedMassDensity_nonneg J μ Eabs hE v x)
  have hX : 0≤X := Real.sqrt_nonneg _
  have hXsq : X^2=(∫ x,continuumWeightedKineticDensity J μ v x)+(∫ x,continuumWeightedMassDensity J μ Eabs v x) :=
    Real.sq_sqrt (add_nonneg hKn hMn)
  let hF := continuumWeightedSourceLeft_memLp J μ Eabs hE hμ v hMI
  have hFbound := continuumWeightedSourceLeft_norm_bound J μ Eabs hE v hF hMI
  have hFle : ‖hF.toLp _‖≤X := by
    apply le_of_sq_le_sq _ hX
    rw [hXsq]
    linarith
  have hSource := continuumContourWeightedSource_bound J μ θ τ β s T Eabs hT hτ hE hμ v u hMI hS htest
  change ‖∫ x,star (J none u x)*continuumContourQP (θ ‖x‖) (τ ‖x‖)*s x‖≤(1+T)*(‖hF.toLp _‖*S) at hSource
  have hSource' := hSource.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFle (norm_nonneg _)) (by positivity : 0≤1+T))
  rw [hEq u,← hXsq] at hcoer
  have hRe := (abs_le.mp (Complex.abs_re_le_norm (∫ x,star (J none u x)*continuumContourQP (θ ‖x‖) (τ ‖x‖)*s x))).2
  change (a/2)*X^2≤_+D*B^2 at hcoer
  have hClose : (a/2)*X^2≤(1+T)*X*S+D*B^2 := by linarith
  exact continuumCoercivityScalarClose (by positivity : 0<a/2) (by positivity : 0≤1+T) hD hX (norm_nonneg _) (norm_nonneg _) hClose

end MolecularGround
