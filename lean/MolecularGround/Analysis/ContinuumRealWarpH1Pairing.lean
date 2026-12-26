module
public import MolecularGround.Analysis.ContinuumRealWarpH1Form
public import MolecularGround.Analysis.ContinuumRealWarpRHS
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumRealWarpH1Form_eq (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (hN : ∀ a,4*‖mol.position a‖+1≤R)
    (E : ℂ) (A : ContinuumBoundedCoefficients)
    (hA : ∀ i j x,A.value i j x=if R≤‖x‖ then
      mol.continuumComplexContourRaw (continuumRealWarpTheta θ σ) (continuumRealWarpTau θ σ) E i j x else 0)
    (u v uc wc wv : ContinuumPhysicalH1)
    (huc : ∀ i : ContinuumJetIndex,(fun x=>star (continuumPhysicalH1Jet i uc x))=ᵐ[volume] fun x=>continuumH1FieldJet u x i)
    (hwc : ∀ i : ContinuumJetIndex,(fun x=>star (continuumPhysicalH1Jet i wc x))=ᵐ[volume] fun x=>continuumWarpedH1FieldJet θ σ u x i)
    (hwv : ∀ i : ContinuumJetIndex,continuumPhysicalH1Jet i wv=ᵐ[volume] fun x=>continuumWarpedH1FieldJet θ σ v x i) :
    inner ℂ wc (continuumTotalContourForm continuumPhysicalH1Jet W E A wv)=
      inner ℂ uc (continuumRealCoulombForm continuumPhysicalH1Jet W E v) := by
  have hForm := continuumTotalContourForm_complex_density continuumPhysicalH1Jet W mol hW continuumPhysicalH1Gradient A
    (continuumRealWarpTheta θ σ) (continuumRealWarpTau θ σ) E R hN hA wc wv
  have hBase := mol.continuumH1ReducedDensity_integrable_and_pairing W hW E u v uc huc
  have hWAE := ae_all_iff.2 hwc
  have hVAE := ae_all_iff.2 hwv
  have hAE : (fun x=>mol.continuumComplexReducedPhysicalDensity R (continuumRealWarpTheta θ σ) (continuumRealWarpTau θ σ) E x
      (fun i=>star (continuumPhysicalH1Jet i wc x)) (fun i=>continuumPhysicalH1Jet i wv x))=ᵐ[volume]
      continuumRealWarpCartesianFn θ σ (mol.continuumH1ReducedDensity E u v) := by
    filter_upwards [hWAE,hVAE] with x hx hy
    simp_rw [hx,hy]
    exact mol.continuumRealWarpH1Density_eq θ hθ σ T M R hR hT hM hsmall hB hτ hflat hN E u v x
  have hSub := continuumRealWarpCartesian_substitution_full θ hθ σ T M R hR hT hM hsmall hB hτ hflat
      (mol.continuumH1ReducedDensity E u v) (mol.continuumH1ReducedDensity_measurable E u v) hBase.1
  rw [hForm.2,integral_congr_ae hAE,hSub.2,hBase.2]

theorem continuumRealWarpH1RHS_eq (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (u uc wc : ContinuumPhysicalH1) (g : R3→ℂ) (hgm : Measurable g) (hg : MemLp g 2 volume)
    (huc : ∀ i : ContinuumJetIndex,(fun x=>star (continuumPhysicalH1Jet i uc x))=ᵐ[volume] fun x=>continuumH1FieldJet u x i)
    (hwc : ∀ i : ContinuumJetIndex,(fun x=>star (continuumPhysicalH1Jet i wc x))=ᵐ[volume] fun x=>continuumWarpedH1FieldJet θ σ u x i) :
    (∫ x,(continuumRealDistortionSlope θ σ ‖x‖:ℂ)*star (continuumPhysicalH1Jet none wc x)*continuumRealWarp θ σ g x)=
      ∫ x,star (continuumPhysicalH1Jet none uc x)*g x := by
  have h := continuumRealWarpRHS_eq θ hθ σ T M R hR hT hM hsmall hB hτ hflat (continuumPhysicalH1Jet none u) g
    (Lp.stronglyMeasurable _).measurable hgm (Lp.memLp _) hg
  calc
    _ = ∫ x,(continuumRealDistortionSlope θ σ ‖x‖:ℂ)*
        continuumRealWarp θ σ (continuumPhysicalH1Jet none u) x*continuumRealWarp θ σ g x := by
      apply integral_congr_ae
      filter_upwards [hwc none] with x hx
      rw [hx]
      rfl
    _ = ∫ x,continuumPhysicalH1Jet none u x*g x := h.2
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [huc none] with x hx
      rw [hx]
      rfl

end MolecularGround
