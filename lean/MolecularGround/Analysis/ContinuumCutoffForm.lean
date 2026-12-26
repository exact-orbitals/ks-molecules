module
public import MolecularGround.Analysis.ContinuumCutoffPhysical
public import MolecularGround.Analysis.ContinuumThresholdEnergyPhysical
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumCutoffForm_commutator (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ τ : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ) (E : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (φ : ℝ→ℝ) (hb : ∀ r<R,deriv φ r=0) (u v U V : ContinuumPhysicalH1)
    (hu : ∀ᵐ x, (fun i=>continuumPhysicalH1Jet i U x)=continuumCutoffJet (φ ‖x‖)
      ((deriv φ ‖x‖:ℝ):ℂ) (continuumDirection x) (fun i=>continuumPhysicalH1Jet i u x))
    (hv : ∀ᵐ x, (fun i=>continuumPhysicalH1Jet i V x)=continuumCutoffJet (φ ‖x‖)
      ((deriv φ ‖x‖:ℝ):ℂ) (continuumDirection x) (fun i=>continuumPhysicalH1Jet i v x)) :
    let J := continuumPhysicalH1Jet
    let A := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ)
    let F : R3→ℂ := fun x=>((deriv φ ‖x‖:ℝ):ℂ)/(2*continuumContourQP (θ ‖x‖) (τ ‖x‖))*
      ((∑ i : Fin 3,(continuumDirection x i:ℂ)*star (J (some i) u x))*J none v x-
        star (J none u x)*(∑ i : Fin 3,(continuumDirection x i:ℂ)*J (some i) v x))
    Integrable F ∧ inner ℂ u (A V)-inner ℂ U (A v)=∫ x,F x := by
  intro J A F
  obtain ⟨hI,hEq⟩ := continuumTotalContourForm_exact_density_and_integrable J W mol hW
    continuumPhysicalH1Gradient θ τ hθ hτm E R T hR hT hQ hτ u V
  obtain ⟨hI',hEq'⟩ := continuumTotalContourForm_exact_density_and_integrable J W mol hW
    continuumPhysicalH1Gradient θ τ hθ hτm E R T hR hT hQ hτ U v
  have hAE : (fun x=>mol.continuumReducedPhysicalDensity R θ τ E x (fun i=>star (J i u x)) (fun i=>J i V x)-
      mol.continuumReducedPhysicalDensity R θ τ E x (fun i=>star (J i U x)) (fun i=>J i v x))=ᵐ[volume] F := by
    filter_upwards [hu,hv,isRelative_id.ae_ne (0:R3)] with x hx hy hx0
    have hxne : x≠0 := by simpa using hx0
    change mol.continuumReducedPhysicalDensity R θ τ E x (fun i=>star (J i u x)) (fun i=>J i V x)-
      mol.continuumReducedPhysicalDensity R θ τ E x (fun i=>star (J i U x)) (fun i=>J i v x)=F x
    change (fun i=>J i U x)=_ at hx
    change (fun i=>J i V x)=_ at hy
    rw [hy,show (fun i=>star (J i U x))=continuumCutoffJet (φ ‖x‖) ((deriv φ ‖x‖:ℝ):ℂ)
       (continuumDirection x) (fun i=>star (J i u x)) by
         exact (congrArg (fun v : ContinuumJetIndex→ℂ=>fun i=>star (v i)) hx).trans (continuumCutoffJet_star _ _ _ _)]
    exact mol.continuumReducedDensity_cutoff_commutator R θ τ E x _ _ _ _ hxne fun hr=>by simp [hb _ hr]
  refine ⟨(hI.sub hI').congr hAE,?_⟩
  change inner ℂ u (continuumTotalContourForm J W E _ V)-inner ℂ U (continuumTotalContourForm J W E _ v)=_
  rw [hEq,hEq',←integral_sub hI hI',integral_congr_ae hAE]

end MolecularGround
