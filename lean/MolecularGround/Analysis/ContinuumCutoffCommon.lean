module
public import MolecularGround.Analysis.ContinuumCutoffForm
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumCutoffCommon_eq (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ τ θ' τ' : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ)
    (hθ' : Measurable θ') (hτm' : Measurable τ') (E : ℂ)
    (R T T' S : ℝ) (hR : 0<R) (hT : 0≤T) (hT' : 0≤T')
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (hτ' : ∀ r,|τ' r|≤T')
    (hcommon : ∀ r<S,θ r=θ' r ∧ τ r=τ' r)
    (u v : ContinuumPhysicalH1)
    (hu : ∀ᵐ x, S≤‖x‖ → ∀ i,continuumPhysicalH1Jet i u x=0) :
    let J := continuumPhysicalH1Jet
    let A := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ)
    let B := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ' τ' hθ' hτm' E R T' hR hT' hQ hτ')
    inner ℂ u (A v)=inner ℂ u (B v) := by
  intro J A B
  rw [continuumTotalContourForm_exact_density J W mol hW continuumPhysicalH1Gradient,
    continuumTotalContourForm_exact_density J W mol hW continuumPhysicalH1Gradient]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  by_cases hr : ‖x‖<S
  · obtain ⟨h1,h2⟩ := hcommon ‖x‖ hr
    unfold Molecule.continuumReducedPhysicalDensity
    rw [h1,h2]
  · have h0 := hx (le_of_not_gt hr)
    change ∀ i,J i u x=0 at h0
    have hz : (fun i=>star (J i u x))=fun _=>0 := by funext i;simp [h0]
    rw [hz]
    unfold Molecule.continuumReducedPhysicalDensity
    split <;> simp [Molecule.continuumContourDensity,continuumRadialJetPair,
      continuumAngularJetPair,continuumPhysicalRadialJetPair]

set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumCutoffCommon_homogeneous (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ τ θ' τ' : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ)
    (hθ' : Measurable θ') (hτm' : Measurable τ') (E : ℂ)
    (R T T' S : ℝ) (hR : 0<R) (hT : 0≤T) (hT' : 0≤T')
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (hτ' : ∀ r,|τ' r|≤T')
    (hcommon : ∀ r<S,θ r=θ' r ∧ τ r=τ' r)
    (v v' : ContinuumPhysicalH1) (g : R3→ℂ) :
    let J := continuumPhysicalH1Jet
    let A := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ)
    let B := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ' τ' hθ' hτm' E R T' hR hT' hQ hτ')
    ContinuumWeakEquation J A (fun x=>continuumContourQP (θ ‖x‖) (τ ‖x‖)) v g →
    ContinuumWeakEquation J B (fun x=>continuumContourQP (θ' ‖x‖) (τ' ‖x‖)) v' g →
    ∀ u : ContinuumPhysicalH1, (∀ᵐ x, S≤‖x‖ → ∀ i,J i u x=0) →
      inner ℂ u (A (v-v'))=0 := by
  intro J A B hv hv' u hu
  rw [map_sub,inner_sub_right (𝕜:=ℂ),mol.continuumCutoffCommon_eq W hW θ τ θ' τ' hθ hτm hθ' hτm' E R T T' S hR hT hT' hQ hτ hτ' hcommon u v' hu,
    hv u,hv' u]
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  by_cases hr : ‖x‖<S
  · obtain ⟨h1,h2⟩ := hcommon ‖x‖ hr
    rw [h1,h2]
  · simp [hx (le_of_not_gt hr) none]

end MolecularGround
