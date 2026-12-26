module

public import MolecularGround.Analysis.ContinuumWeightedFormIdentity

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Weighted weak form identity, with arbitrary smooth bounded phase
difference and bounded exponential weights. The test is constructed, not
postulated. -/
theorem continuumWeightedForm_exact_integral_and_test
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3→ℂ) (g : Fin 3→R3→ℂ), HasH1Gradient f g → ∃ u : H, J none u =ᵐ[volume] f)
    (θ τ μ β : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β)
    (hμs : ContDiff ℝ ∞ μ) (hτm : Measurable τ) (E : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (R₀ B M P : ℝ) (hR₀ : 0<R₀) (hM : 0≤M) (hP : 0≤P)
    (hflatμ : ∀ t<R₀, μ t=μ 0) (hflatφ : ∀ t<R₀, θ t-β t=θ 0-β 0)
    (hB : ∀ t, μ t≤B) (hμ : ∀ t, |deriv μ t|≤M) (hφ : ∀ t, |deriv θ t-deriv β t|≤P)
    (v : H) :
    ∃ u : H,
      Integrable (continuumWeightedPhysicalDensity J mol R θ τ μ β E v) ∧
      inner ℂ u (continuumTotalContourForm J W E
        (mol.continuumPhysicalContourCoefficients θ τ hθ.continuous.measurable hτm E R T hR hT hQ hτ) v)=
        (∫ x, continuumWeightedPhysicalDensity J mol R θ τ μ β E v x) ∧
      (∀ᵐ x ∂volume, star (J none u x)=Complex.exp (((θ ‖x‖-β ‖x‖:ℝ):ℂ)*Complex.I)*
        (Real.exp (μ ‖x‖):ℂ)^2*star (J none v x)) := by
  let φ : ℝ→ℝ := fun t => θ t-β t
  have hφs : ContDiff ℝ ∞ φ := hθ.sub hβ
  have hφd (t : ℝ) : deriv φ t=deriv θ t-deriv β t :=
    ((hθ.differentiable (by simp) t).hasDerivAt.sub (hβ.differentiable (by simp) t).hasDerivAt).deriv
  obtain ⟨u,hu⟩ := continuumWeightedDomainTest_exists J hG hV μ φ hμs hφs R₀ B M P hR₀ hM hP
    hflatμ hflatφ hB hμ (fun t => by rw [hφd]; exact hφ t) v
  obtain ⟨hDI,hForm⟩ := continuumTotalContourForm_exact_density_and_integrable J W mol hW hG θ τ
    hθ.continuous.measurable hτm E R T hR hT hQ hτ u v
  have hAE : (fun x => mol.continuumReducedPhysicalDensity R θ τ E x (fun i => star (J i u x)) (fun i => J i v x)) =ᵐ[volume]
      continuumWeightedPhysicalDensity J mol R θ τ μ β E v := by
    filter_upwards [hu] with x hx
    unfold continuumWeightedPhysicalDensity
    rw [hx]
    have hJet : continuumWeightedTestJet (Real.exp (μ ‖x‖)) (φ ‖x‖) 0 (deriv μ ‖x‖) (deriv φ ‖x‖) 0
        (continuumDirection x) (fun i => J i v x) =
        continuumWeightedTestJet (Real.exp (μ ‖x‖)) (θ ‖x‖) (β ‖x‖) (deriv μ ‖x‖) (deriv θ ‖x‖) (deriv β ‖x‖)
        (continuumDirection x) (fun i => J i v x) := by
      funext i
      cases i <;> simp [continuumWeightedTestJet,φ,hφd]
    rw [hJet]
  refine ⟨u,hDI.congr hAE,hForm.trans (integral_congr_ae hAE),?_⟩
  filter_upwards [hu] with x hx
  have h := congrFun hx none
  simpa [continuumWeightedTestJet,φ] using h

end MolecularGround

