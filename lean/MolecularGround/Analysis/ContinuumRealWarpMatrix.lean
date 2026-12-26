module
public import MolecularGround.Analysis.ContinuumRealWarpResolvent
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumRealWarp_matrix_eq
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
    (f g fWarp gWarp : ContinuumL2)
    (hfWarp : fWarp=ᵐ[volume] continuumRealWarpWeightedSource θ σ f)
    (hgWarp : gWarp=ᵐ[volume] continuumRealWarpWeightedSource θ σ g) :
    let v := Ring.inverse (continuumRealCoulombForm continuumPhysicalH1Jet W E) ((continuumPhysicalH1Jet none).adjoint f)
    let w := Ring.inverse (continuumTotalContourForm continuumPhysicalH1Jet W E A) ((continuumPhysicalH1Jet none).adjoint fWarp)
    (∫ x,gWarp x*continuumPhysicalH1Jet none w x)=∫ x,g x*continuumPhysicalH1Jet none v x := by
  intro v w
  have hCorr := mol.continuumRealWarp_resolvent_correspondence W hW θ hθ σ T M R hR hT hM hsmall hB hτ hflat hN E A hA hReal hWarp f fWarp hfWarp none
  change continuumPhysicalH1Jet none w=ᵐ[volume] continuumRealWarp θ σ (continuumPhysicalH1Jet none v) at hCorr
  have hsmall' : |σ| * T≤1/2 := hsmall.trans (by norm_num)
  have hRHS := continuumRealWarpRHS_eq θ hθ σ T M R hR hT hM hsmall' hB hτ hflat g
    (continuumPhysicalH1Jet none v) (Lp.stronglyMeasurable g).measurable (Lp.stronglyMeasurable _).measurable (Lp.memLp g) (Lp.memLp _)
  rw [←hRHS.2]
  apply integral_congr_ae
  filter_upwards [hCorr,hgWarp] with x hx hy
  rw [hx,hy]
  unfold continuumRealWarpWeightedSource
  rw [Complex.real_smul,mul_assoc]

end MolecularGround
