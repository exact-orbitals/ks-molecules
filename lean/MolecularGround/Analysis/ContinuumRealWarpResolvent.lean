module
public import MolecularGround.Analysis.ContinuumRealWarpInverseH1
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumRealWarpWeightedSource (θ : ℝ→ℝ) (σ : ℝ) (g : R3→ℂ) (x : R3) : ℂ :=
  continuumRealDistortionSlope θ σ ‖x‖ • continuumRealWarp θ σ g x

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumRealWarp_solution (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/4)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (hN : ∀ a,4*‖mol.position a‖+1≤R)
    (E : ℂ) (A : ContinuumBoundedCoefficients)
    (hA : ∀ i j x,A.value i j x=if R≤‖x‖ then
      mol.continuumComplexContourRaw (continuumRealWarpTheta θ σ) (continuumRealWarpTau θ σ) E i j x else 0)
    (v : ContinuumPhysicalH1) (g : ContinuumL2)
    (hv : continuumRealCoulombForm continuumPhysicalH1Jet W E v=(continuumPhysicalH1Jet none).adjoint g)
    (gWarp : ContinuumL2) (hgWarp : gWarp=ᵐ[volume] continuumRealWarpWeightedSource θ σ g) :
    ∃ w : ContinuumPhysicalH1,
      (∀ i,continuumPhysicalH1Jet i w=ᵐ[volume] fun x=>continuumWarpedH1FieldJet θ σ v x i) ∧
      continuumTotalContourForm continuumPhysicalH1Jet W E A w=(continuumPhysicalH1Jet none).adjoint gWarp := by
  have hsmall' : |σ| * T≤1/2 := hsmall.trans (by norm_num)
  obtain ⟨w,hw⟩ := continuumRealWarpH1_exists θ hθ σ T M R hR hT hM hsmall' hB hτ hflat v
  refine ⟨w,hw,?_⟩
  apply ext_inner_left ℂ
  intro wc
  obtain ⟨z,hz⟩ := continuumConjugateJet_exists continuumPhysicalH1Jet continuumPhysicalH1Gradient continuumPhysicalH1Representative wc
  obtain ⟨u,hu⟩ := continuumRealWarpH1_surjective θ hθ σ T M R hR hT hM hsmall hB hτ hflat z
  obtain ⟨uc,huc⟩ := continuumConjugateJet_exists continuumPhysicalH1Jet continuumPhysicalH1Gradient continuumPhysicalH1Representative u
  have hUC : ∀ i : ContinuumJetIndex,(fun x=>star (continuumPhysicalH1Jet i uc x))=ᵐ[volume] fun x=>continuumH1FieldJet u x i := by
    intro i
    filter_upwards [huc i] with x hx
    rw [hx,star_star]
    rfl
  have hWC : ∀ i : ContinuumJetIndex,(fun x=>star (continuumPhysicalH1Jet i wc x))=ᵐ[volume] fun x=>continuumWarpedH1FieldJet θ σ u x i :=
    fun i=>(hz i).symm.trans (hu i)
  have hF := mol.continuumRealWarpH1Form_eq W hW θ hθ σ T M R hR hT hM hsmall' hB hτ hflat hN E A hA u v uc wc w hUC hWC hw
  apply hF.trans
  rw [hv]
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  simp_rw [continuumComplex_inner_eq_star]
  rw [←continuumRealWarpH1RHS_eq θ hθ σ T M R hR hT hM hsmall' hB hτ hflat u uc wc g
      (Lp.stronglyMeasurable g).measurable (Lp.memLp g) hUC hWC]
  apply integral_congr_ae
  filter_upwards [hgWarp] with x hx
  rw [hx]
  unfold continuumRealWarpWeightedSource
  rw [Complex.real_smul]
  ring

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumRealWarp_resolvent_correspondence
    (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/4)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (hN : ∀ a,4*‖mol.position a‖+1≤R)
    (E : ℂ) (A : ContinuumBoundedCoefficients)
    (hA : ∀ i j x,A.value i j x=if R≤‖x‖ then
      mol.continuumComplexContourRaw (continuumRealWarpTheta θ σ) (continuumRealWarpTau θ σ) E i j x else 0)
    (hReal : IsUnit (continuumRealCoulombForm continuumPhysicalH1Jet W E))
    (hWarp : IsUnit (continuumTotalContourForm continuumPhysicalH1Jet W E A))
    (g gWarp : ContinuumL2) (hgWarp : gWarp=ᵐ[volume] continuumRealWarpWeightedSource θ σ g) :
    ∀ i : ContinuumJetIndex,
      continuumPhysicalH1Jet i (Ring.inverse (continuumTotalContourForm continuumPhysicalH1Jet W E A)
        ((continuumPhysicalH1Jet none).adjoint gWarp))=ᵐ[volume]
      fun x=>continuumWarpedH1FieldJet θ σ
        (Ring.inverse (continuumRealCoulombForm continuumPhysicalH1Jet W E) ((continuumPhysicalH1Jet none).adjoint g)) x i := by
  let v := Ring.inverse (continuumRealCoulombForm continuumPhysicalH1Jet W E) ((continuumPhysicalH1Jet none).adjoint g)
  have hv : continuumRealCoulombForm continuumPhysicalH1Jet W E v=(continuumPhysicalH1Jet none).adjoint g := by
    have h := congrArg (fun L : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1=>L ((continuumPhysicalH1Jet none).adjoint g))
      (Ring.mul_inverse_cancel _ hReal)
    exact h
  obtain ⟨w,hw,hwEq⟩ := mol.continuumRealWarp_solution W hW θ hθ σ T M R hR hT hM hsmall hB hτ hflat hN E A hA v g hv gWarp hgWarp
  have h := congrArg (fun L : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1=>L w) (Ring.inverse_mul_cancel _ hWarp)
  change Ring.inverse (continuumTotalContourForm continuumPhysicalH1Jet W E A)
    (continuumTotalContourForm continuumPhysicalH1Jet W E A w)=w at h
  rw [hwEq] at h
  rw [h]
  exact hw

end MolecularGround
