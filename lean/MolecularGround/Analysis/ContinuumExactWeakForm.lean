module

public import MolecularGround.Analysis.ContinuumReducedFormCancellation

/-! The bounded contour operator has exactly the reduced physical
weak form on the whole H¹ domain. The radial discrepancy has zero
integral for arbitrary weak H¹ fields, not just smooth compact tests. -/

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumTotalContourForm_exact_density_and_integrable
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (θ τ : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ) (E : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (u v : H) :
    Integrable (fun x => mol.continuumReducedPhysicalDensity R θ τ E x (fun i => star (J i u x)) (fun i => J i v x)) ∧
    inner ℂ u (continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ) v) =
      ∫ x,mol.continuumReducedPhysicalDensity R θ τ E x (fun i => star (J i u x)) (fun i => J i v x) :=
  continuumTotalContourForm_reduced_density_integral J W mol hW hG E _ u v _ fun x hx =>
    continuumFormDensity_pointwise J mol θ τ hθ hτm E R T hR hT hQ hτ u v x hx

theorem continuumTotalContourForm_exact_density
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (θ τ : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ) (E : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (u v : H) :
    inner ℂ u (continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ) v) =
      ∫ x,mol.continuumReducedPhysicalDensity R θ τ E x (fun i => star (J i u x)) (fun i => J i v x) :=
  (continuumTotalContourForm_exact_density_and_integrable J W mol hW hG θ τ hθ hτm E R T hR hT hQ hτ u v).2

end MolecularGround
