module
public import MolecularGround.Analysis.ContinuumCutoffCommon
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

/- The source supported inside the cutoff tests the difference of the
two contour solutions by the annular commutator. -/
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumCutoffSource_identity (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ τ θ' τ' : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ)
    (hθ' : Measurable θ') (hτm' : Measurable τ') (E : ℂ)
    (R T T' S : ℝ) (hR : 0<R) (hT : 0≤T) (hT' : 0≤T')
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (hτ' : ∀ r,|τ' r|≤T')
    (hcommon : ∀ r<S,θ r=θ' r ∧ τ r=τ' r)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hB : IsBoundedSmooth (fun x : R3=>φ ‖x‖))
    (hb : ∀ r<R,deriv φ r=0) (hcut : ∀ r≥S,φ r=0 ∧ deriv φ r=0)
    (v v' y : ContinuumPhysicalH1) (g s : R3→ℂ)
    (hs : ∀ᵐ x,φ ‖x‖*s x=s x) :
    let J := continuumPhysicalH1Jet
    let A := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ)
    let B := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ' τ' hθ' hτm' E R T' hR hT' hQ hτ')
    let q := fun x : R3=>continuumContourQP (θ ‖x‖) (τ ‖x‖)
    let z := v-v'
    let F : R3→ℂ := fun x=>((deriv φ ‖x‖:ℝ):ℂ)/(2*q x)*
      ((∑ i : Fin 3,(continuumDirection x i:ℂ)*J (some i) y x)*J none z x-
        J none y x*(∑ i : Fin 3,(continuumDirection x i:ℂ)*J (some i) z x))
    ContinuumWeakEquation J A q v g →
    ContinuumWeakEquation J B (fun x=>continuumContourQP (θ' ‖x‖) (τ' ‖x‖)) v' g →
    ContinuumWeakEquation J A q y s →
    Integrable F ∧ continuumBilinearIntegral (J none z) q s=∫ x,F x := by
  intro J A B q z F hv hv' hy
  obtain ⟨yc,hyc⟩ := continuumConjugateJet_exists J continuumPhysicalH1Gradient continuumPhysicalH1Representative y
  obtain ⟨Y,hY⟩ := continuumRadialCutoff_jet φ hφ hB yc
  obtain ⟨Z,hZ⟩ := continuumRadialCutoff_jet φ hφ hB z
  obtain ⟨Zc,hZc⟩ := continuumConjugateJet_exists J continuumPhysicalH1Gradient continuumPhysicalH1Representative Z
  have hYzero : ∀ᵐ x,S≤‖x‖ → ∀ i,J i Y x=0 := by
    filter_upwards [hY] with x hx hr i
    change (fun i=>J i Y x)=_ at hx
    rw [congrFun hx i]
    obtain ⟨h0,h1⟩ := hcut ‖x‖ hr
    cases i <;> simp [continuumCutoffJet,h0,h1]
  have hhom := mol.continuumCutoffCommon_homogeneous W hW θ τ θ' τ' hθ hτm hθ' hτm' E R T T' S
    hR hT hT' hQ hτ hτ' hcommon v v' g hv hv' Y hYzero
  change inner ℂ Y (A z)=0 at hhom
  obtain ⟨hI,hCom⟩ := mol.continuumCutoffForm_commutator W hW θ τ hθ hτm E R T hR hT hQ hτ φ hb yc z Y Z hY hZ
  have hAE : (fun x=>((deriv φ ‖x‖:ℝ):ℂ)/(2*q x)*
      ((∑ i : Fin 3,(continuumDirection x i:ℂ)*star (J (some i) yc x))*J none z x-
        star (J none yc x)*(∑ i : Fin 3,(continuumDirection x i:ℂ)*J (some i) z x)))=ᵐ[volume] F := by
    filter_upwards [ae_all_iff.2 hyc] with x hx
    unfold F
    simp_rw [hx,star_star]
  have hSym := continuumTotalContourForm_bilinear_symm J W mol hW continuumPhysicalH1Gradient θ τ hθ hτm E R T hR hT hQ hτ y Z yc Zc hyc hZc
  change inner ℂ yc (A Z)=inner ℂ Zc (A y) at hSym
  change inner ℂ yc (A Z)-inner ℂ Y (A z)=_ at hCom
  rw [hhom,sub_zero,hSym,continuumWeakEquation_pairing J A q y Z Zc s (hZc none) hy,integral_congr_ae hAE] at hCom
  refine ⟨hI.congr hAE,?_⟩
  rw [←hCom]
  unfold continuumBilinearIntegral
  apply integral_congr_ae
  filter_upwards [hZ,hs] with x hx hsx
  change (fun i=>J i Z x)=_ at hx
  rw [congrFun hx none]
  simp only [continuumCutoffJet]
  calc
    J none z x*q x*s x=J none z x*q x*((φ ‖x‖:ℂ)*s x) := by rw [hsx]
    _ = _ := by ring

end MolecularGround
