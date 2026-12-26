module

public import MolecularGround.Analysis.ContinuumWeightedExteriorForm

open MeasureTheory Filter Set
open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem continuumWeightedExteriorLower_aemeasurable
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule) (η Eabs : ℝ)
    (μ : ℝ→ℝ) (hm : ContDiff ℝ ∞ μ) (v : H) :
    AEMeasurable (continuumWeightedExteriorLower J mol η Eabs μ v) volume := by
  have hJ (i : ContinuumJetIndex) : AEMeasurable (fun x => J i v x) volume :=
    (Lp.memLp (J i v)).aestronglyMeasurable.aemeasurable
  have hdir : Measurable continuumDirection := by unfold continuumDirection; fun_prop
  have hdirc (i : Fin 3) : Measurable (fun x : R3 => continuumDirection x i) :=
    by unfold continuumDirection; fun_prop
  have hmu : Measurable μ := hm.continuous.measurable
  have hder : Measurable (deriv μ) := (hm.continuous_deriv (by simp)).measurable
  unfold continuumWeightedExteriorLower continuumWeightedAngularSq continuumWeightedReducedDerivative
  dsimp only
  fun_prop

theorem continuumWeightedExteriorLower_nonneg
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule) (η Eabs : ℝ)
    (μ : ℝ→ℝ) (v : H) (x : R3) (hx : x≠0) (hη : 0≤η) (hη' : η≤Real.pi)
    (hE : 0≤Eabs) : 0≤continuumWeightedExteriorLower J mol η Eabs μ v x := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hη hη'
  have hZ : 0≤∑ a, mol.charge a := Finset.sum_nonneg (fun a _ => (mol.charge_pos a).le)
  have hAngular := continuumWeightedAngularSq_nonneg ‖x‖ (Real.exp (μ ‖x‖)) (continuumDirection x)
    (fun i => J i v x) (continuumDirection_sum_sq x hx)
  unfold continuumWeightedExteriorLower
  dsimp only
  positivity

/-- The weighted exterior lower integrand is integrable and its
integral is bounded by the real part of the weak-form exterior
integral, as a consequence of the proved pointwise estimates. -/
theorem continuumWeightedExterior_integral_of_pointwise
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (θ τ μ β : ℝ→ℝ) (η Eabs R L : ℝ) (E : ℂ) (v : H)
    (hm : ContDiff ℝ ∞ μ) (hη : 0≤η) (hη' : η≤Real.pi)
    (hE : 0≤Eabs) (hL : 0<L)
    (hD : Integrable (continuumWeightedPhysicalDensity J mol R θ τ μ β E v))
    (hP : ∀ x : R3, L≤‖x‖ → continuumWeightedExteriorLower J mol η Eabs μ v x≤
      (continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re) :
    let U : Set R3 := {x | L≤‖x‖}
    IntegrableOn (continuumWeightedExteriorLower J mol η Eabs μ v) U ∧
      (∫ x in U, continuumWeightedExteriorLower J mol η Eabs μ v x)≤
        (∫ x in U, continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re := by
  intro U
  have hU : MeasurableSet U := measurableSet_le measurable_const continuous_norm.measurable
  have hRI : IntegrableOn (fun x => (continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re) U :=
    hD.re.integrableOn
  have hLo : AEStronglyMeasurable (continuumWeightedExteriorLower J mol η Eabs μ v) (volume.restrict U) :=
    (continuumWeightedExteriorLower_aemeasurable J mol η Eabs μ hm v).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hA : ∀ᵐ x ∂volume.restrict U, continuumWeightedExteriorLower J mol η Eabs μ v x≤
      (continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re := by
    filter_upwards [ae_restrict_mem hU] with x hx
    exact hP x hx
  have hLI : IntegrableOn (continuumWeightedExteriorLower J mol η Eabs μ v) U := by
    apply hRI.mono' hLo
    filter_upwards [ae_restrict_mem hU] with x hx
    have hx0 := norm_pos_iff.1 (hL.trans_le hx)
    rw [Real.norm_of_nonneg (continuumWeightedExteriorLower_nonneg J mol η Eabs μ v x hx0 hη hη' hE)]
    exact hP x hx
  refine ⟨hLI,?_⟩
  have h := integral_mono_ae hLI hRI hA
  have he : (∫ x in U, (continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re) = (∫ x in U, continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re := integral_re (μ:=volume.restrict U) hD.integrableOn
  rw [he] at h
  exact h

end MolecularGround

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem continuumWeightedExterior_integral
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (θ τ μ β : ℝ→ℝ) (δ η energyArg Eabs R L ε σ : ℝ) (v : H)
    (hm : ContDiff ℝ ∞ μ) (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16)
    (hR : 0<R) (hL : R≤L) (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hθ : ∀ r≥L, 4*η≤θ r) (hθ' : ∀ r≥L, θ r≤Real.pi/2+δ)
    (hτ : ∀ r≥L, 0≤τ r) (hτ' : ∀ r≥L, τ r≤η)
    (hβ : ∀ r≥L, β r= -Real.pi/2+2*η) (hβ' : ∀ r≥L, deriv β r=0)
    (hE : 0≤Eabs)
    (hRsmall : ∀ r≥L, (∑ a,6*mol.charge a*‖mol.position a‖)/r≤Real.sin η*(∑ a, mol.charge a)/4)
    (hP : ∀ r≥L, (4*η≤2*θ r+energyArg ∧ 2*θ r+energyArg≤Real.pi-4*η) ∨
      Eabs*r≤Real.sin η*(∑ a, mol.charge a)/8)
    (hε : 0≤ε) (hσ : 0≤σ)
    (hμ : ∀ r≥L, |deriv μ r| * Real.sqrt r≤ε) (hdθ : ∀ r≥L, |deriv θ r| * Real.sqrt r≤σ)
    (hsmallD : (2*ε+σ)/4+(ε^2+σ*ε)/2≤Real.sin η/8)
    (hsmallV : (2*ε+σ)/4+(ε^2+σ*ε)/2≤Real.sin η*(∑ a, mol.charge a)/4)
    (hD : Integrable (continuumWeightedPhysicalDensity J mol R θ τ μ β
      ((Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)) v)) :
    let U : Set R3 := {x | L≤‖x‖}
    IntegrableOn (continuumWeightedExteriorLower J mol η Eabs μ v) U ∧
      (∫ x in U, continuumWeightedExteriorLower J mol η Eabs μ v x)≤
        (∫ x in U, continuumWeightedPhysicalDensity J mol R θ τ μ β
          ((Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)) v x).re := by
  apply continuumWeightedExterior_integral_of_pointwise J mol θ τ μ β η Eabs R L _ v hm hη.le (by linarith [Real.pi_pos]) hE (hR.trans_le hL) hD
  intro x hx
  exact continuumWeightedPhysicalDensity_exterior_coercive J mol θ τ μ β δ η energyArg Eabs R ε σ v x
    hη hδ hδ' hR (hL.trans hx) hQ (hθ _ hx) (hθ' _ hx) (hτ _ hx) (hτ' _ hx)
    (hβ _ hx) (hβ' _ hx) hE (hRsmall _ hx) (hP _ hx) hε hσ (hμ _ hx) (hdθ _ hx) hsmallD hsmallV

end MolecularGround
