module

public import MolecularGround.Analysis.ContinuumWeightedCoerciveAssembly

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Join the exterior and interior estimates by the exact disjoint
partition of physical volume. The Coulomb loss remains localized. -/
theorem continuumWeightedGlobalAssembly
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (θ τ μ β : ℝ→ℝ) (η Eabs R L a c C₀ : ℝ) (E : ℂ) (v : H)
    (ha : 0<a) (hac : a≤c/4) (hc : 0≤c)
    (hη : 0≤η) (hη' : η≤Real.pi)
    (haη : a≤Real.sin η/8) (haZ : a≤Real.sin η*(∑ i,mol.charge i)/4)
    (hE : 0≤Eabs) (hL : 0<L)
    (hμ : ∀ r<L, μ r=0) (hμ' : ∀ r<L, deriv μ r=0)
    (hK : Integrable (continuumWeightedKineticDensity J μ v))
    (hMass : Integrable (continuumWeightedMassDensity J μ Eabs v))
    (hD : Integrable (continuumWeightedPhysicalDensity J mol R θ τ μ β E v))
    (hInner : (∫ x in ball (0:R3) L, continuumInteriorKineticLower J c v x)-
      C₀*‖continuumBallMultiplier L (J none v)‖^2-
      (∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2) ≤
      (∫ x in ball (0:R3) L, continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re)
    (hOuterI : IntegrableOn (continuumWeightedExteriorLower J mol η Eabs μ v) {x | L≤‖x‖})
    (hOuter : (∫ x in {x : R3 | L≤‖x‖}, continuumWeightedExteriorLower J mol η Eabs μ v x)≤
      (∫ x in {x : R3 | L≤‖x‖}, continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re) :
    a*((∫ x,continuumWeightedKineticDensity J μ v x)+
      (∫ x in {x : R3 | L≤‖x‖}, continuumWeightedMassDensity J μ Eabs v x)) ≤
      (∫ x,continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re+
      C₀*‖continuumBallMultiplier L (J none v)‖^2+
      (∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2) := by
  let U := ball (0:R3) L
  let V : Set R3 := {x | L≤‖x‖}
  let K := continuumWeightedKineticDensity J μ v
  let M := continuumWeightedMassDensity J μ Eabs v
  let D := continuumWeightedPhysicalDensity J mol R θ τ μ β E v
  have hUV : Uᶜ=V := by ext x; simp [U,V,mem_ball,dist_zero_right,not_lt]
  have hZI : ∀ᵐ x ∂volume.restrict U, x≠0 := by
    apply ae_mono Measure.restrict_le_self
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    simpa using hx
  have hInPt : (fun x => a*K x) ≤ᵐ[volume.restrict U] continuumInteriorKineticLower J c v := by
    filter_upwards [ae_restrict_mem measurableSet_ball,hZI] with x hx hx0
    have hxr : ‖x‖<L := by simpa [U,mem_ball,dist_zero_right] using hx
    exact continuumInteriorKineticLower_dominates J μ c a hac hc v x hx0 (hμ _ hxr) (hμ' _ hxr)
  have hIn := integral_mono_ae ((hK.const_mul a).integrableOn)
    (continuumInteriorKineticLower_integrable J hG c v).integrableOn hInPt
  have hVM : MeasurableSet V := by rw [← hUV]; exact measurableSet_ball.compl
  have hOutPt : (fun x => a*(K x+M x)) ≤ᵐ[volume.restrict V] continuumWeightedExteriorLower J mol η Eabs μ v := by
    filter_upwards [ae_restrict_mem hVM] with x hx
    have hx0 := norm_pos_iff.1 (hL.trans_le hx)
    exact continuumExteriorLower_dominates J mol μ η Eabs a haη haZ hη hη' hE v x hx0
  have hOut := integral_mono_ae (((hK.add hMass).const_mul a).integrableOn) hOuterI hOutPt
  have hInEq : (∫ x in U,a*K x)=a*(∫ x in U,K x) := integral_const_mul _ _
  have hOutEq : (∫ x in V,a*(K x+M x))=a*((∫ x in V,K x)+(∫ x in V,M x)) := by
    rw [integral_const_mul,integral_add hK.integrableOn hMass.integrableOn]
  rw [hInEq] at hIn
  change (∫ x in V,a*(K x+M x))≤(∫ x in V,continuumWeightedExteriorLower J mol η Eabs μ v x) at hOut
  rw [hOutEq] at hOut
  have hKsplit : (∫ x in U,K x)+(∫ x in V,K x)=∫ x,K x := by
    rw [← hUV]
    exact integral_add_compl measurableSet_ball hK
  have hDsplit : (∫ x in U,D x)+(∫ x in V,D x)=∫ x,D x := by
    rw [← hUV]
    exact integral_add_compl measurableSet_ball hD
  have hDr := congrArg Complex.re hDsplit
  rw [Complex.add_re] at hDr
  change (∫ x in U,continuumInteriorKineticLower J c v x)-C₀*‖continuumBallMultiplier L (J none v)‖^2-
    (∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2) ≤ (∫ x in U,D x).re at hInner
  change (∫ x in V,continuumWeightedExteriorLower J mol η Eabs μ v x)≤(∫ x in V,D x).re at hOuter
  change a*((∫ x,K x)+(∫ x in V,M x))≤(∫ x,D x).re+
    C₀*‖continuumBallMultiplier L (J none v)‖^2+(∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2)
  rw [← hKsplit,← hDr]
  linarith only [hIn,hOut,hInner,hOuter]

end MolecularGround

