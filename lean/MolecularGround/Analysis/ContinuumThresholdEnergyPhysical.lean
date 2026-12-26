module

public import MolecularGround.Analysis.ContinuumThresholdEnergyAlgebra

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Physical contour E-F pairing. Both inputs are global H¹;
no limiting state or cutoff enters. -/
theorem continuumThresholdEnergyPhysical
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2) (mol : Molecule)
    (hW : ∀ v,W v=ᵐ[volume] fun x => mol.potential x • J none v x)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3 → ℂ) (g : Fin 3 → R3 → ℂ),HasH1Gradient f g → ∃ u : H,J none u=ᵐ[volume] f)
    (θ τ : ℝ → ℝ) (hθ : Measurable θ) (hτm : Measurable τ) (E F : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T) (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (hReal : ∀ r<R,θ r=0 ∧ τ r=0) (v y : H) (s g : R3 → ℂ) :
    let AE := continuumTotalContourForm J W E (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ)
    let AF := continuumTotalContourForm J W F (mol.continuumPhysicalContourCoefficients θ τ hθ hτm F R T hR hT hQ hτ)
    let q := fun x : R3 => continuumContourQP (θ ‖x‖) (τ ‖x‖)
    ContinuumWeakEquation J AE q v s → ContinuumWeakEquation J AF q y g →
    continuumBilinearIntegral (J none v) q g=continuumBilinearIntegral (J none y) q s+(E-F)*continuumBilinearIntegral (J none v) q (J none y) := by
  intro AE AF q hv hy
  obtain ⟨vc,hvc⟩ := continuumConjugateJet_exists J hG hV v
  obtain ⟨yc,hyc⟩ := continuumConjugateJet_exists J hG hV y
  have hSym : inner ℂ vc (AF y)=inner ℂ yc (AF v) :=
    continuumTotalContourForm_bilinear_symm J W mol hW hG θ τ hθ hτm F R T hR hT hQ hτ v y vc yc hvc hyc
  have hFE : inner ℂ yc (AF v)-inner ℂ yc (AE v)=(E-F)*continuumBilinearIntegral (J none v) q (J none y) := by
    unfold continuumBilinearIntegral
    let w : R3 → ContinuumJetIndex → ℂ := fun x i => star (J i yc x)
    let z : R3 → ContinuumJetIndex → ℂ := fun x i => J i v x
    have hE := continuumTotalContourForm_exact_density_and_integrable J W mol hW hG θ τ hθ hτm E R T hR hT hQ hτ yc v
    have hF := continuumTotalContourForm_exact_density_and_integrable J W mol hW hG θ τ hθ hτm F R T hR hT hQ hτ yc v
    change inner ℂ yc (AF v)-inner ℂ yc (AE v)=_
    calc
      _ = (∫ x,mol.continuumReducedPhysicalDensity R θ τ F x (w x) (z x))-
          (∫ x,mol.continuumReducedPhysicalDensity R θ τ E x (w x) (z x)) := congrArg₂ (·-·) hF.2 hE.2
      _ = (E-F)*(∫ x,w x none*q x*z x none) := continuumThresholdEnergyDensity_shift mol R θ τ hReal E F w z hE.1 hF.1
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hyc none] with x hx
        unfold w z
        rw [hx,star_star]
        ring
  exact continuumThresholdEnergyAlgebra J AE AF q E F v y vc yc s g (hvc none) (hyc none) hSym hFE hv hy

end MolecularGround
