module
public import MolecularGround.Analysis.ContinuumRealWarpMatrix
public import MolecularGround.Analysis.ContinuumAnalyticTDomain
public import MolecularGround.Analysis.ContinuumPhysicalFormBase
public import MolecularGround.Analysis.ContinuumRealContour
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPhysicalRealCoulombForm_nonreal (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (E : ℂ) (hE : E.im≠0) :
    IsUnit (continuumRealCoulombForm continuumPhysicalH1Jet W E) := by
  apply continuumRealCoulombForm_nonreal_isUnit mol continuumPhysicalH1Jet W hW continuumPhysicalH1Gradient continuumPhysicalH1Representative _ E hE
  exact continuumH1_normSq

theorem Molecule.continuumTEntry_zeroProfile (mol : Molecule) (θ τ : ℝ→ℝ) (E : ℂ)
    (R d : ℝ) (hR : 0<R) (hd : 0<d) (hN : ∀ a,4*‖mol.position a‖+1≤R)
    (i j : ContinuumJetIndex) (x : R3) :
    mol.continuumTEntry (fun _=>0) θ (fun _=>0) τ E R d 0 i j x=0 := by
  rw [show (0:ℂ)=((0:ℝ):ℂ) by norm_num,mol.continuumTEntry_real _ _ _ _ E R d 0 hd (by simp)]
  simp only [zero_mul,add_zero]
  have h := continuumPhysicalContourCoefficients_zero mol E R 0 hR le_rfl hN i j x
  unfold Molecule.continuumPhysicalContourCoefficients at h
  exact h

theorem Molecule.continuumTEntry_realWarp (mol : Molecule) (θ : ℝ→ℝ) (E : ℂ)
    (R d σ : ℝ) (hz : -(σ:ℂ)*Complex.I∈continuumTDomain d)
    (i j : ContinuumJetIndex) (x : R3) :
    mol.continuumTEntry (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r) E R d (-(σ:ℂ)*Complex.I) i j x=
    if R≤‖x‖ then mol.continuumComplexContourRaw (continuumRealWarpTheta θ σ) (continuumRealWarpTau θ σ) E i j x else 0 := by
  unfold Molecule.continuumTEntry
  have h := continuumTDomain_subset_closed d hz
  simp only [h,true_and]
  have hθ : continuumAffineProfileComplex (fun _=>0) θ (-(σ:ℂ)*Complex.I)=continuumRealWarpTheta θ σ := by
    funext r
    unfold continuumAffineProfileComplex continuumRealWarpTheta
    simp
  have hτ : continuumAffineProfileComplex (fun _=>0) (fun r=>r*deriv θ r) (-(σ:ℂ)*Complex.I)=continuumRealWarpTau θ σ := by
    funext r
    unfold continuumAffineProfileComplex continuumRealWarpTau
    simp
  rw [hθ,hτ]

end MolecularGround
