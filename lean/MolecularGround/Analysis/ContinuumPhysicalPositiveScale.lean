module
public import MolecularGround.Analysis.ContinuumNonnegativeSpectralAtoms
public import MolecularGround.Analysis.ContinuumMatrixSolution
public import MolecularGround.Analysis.ContinuumFredholmPhysicalFormBound
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMolecular_nonnegative_denominator_injective (mol : Molecule) (hn : 0 < mol.numNuclei)
    (b : ℝ) (hb : 0≤b) (c : ℝ) (B : ContinuumL2→L[ℂ] ContinuumL2) (hB : IsShiftedInverse mol c B) :
    Function.Injective (continuumDenominator B ((c+b:ℝ):ℂ)) := by
  intro f g hfg
  let x := f-g
  have hx : continuumDenominator B ((c+b:ℝ):ℂ) x=0 := by dsimp [x];rw [map_sub,hfg,sub_self]
  have hx' : x=((c+b:ℝ):ℂ) • B x := by rw [continuumDenominator_apply] at hx;exact sub_eq_zero.mp hx
  have hu : B x=0 := by
    apply continuumNonnegativeWeakEigen_zero mol hn b hb c B hB
    intro η hη
    have h := (hB.eq_iff x (B x)).1 rfl η hη
    have hh : (∫ y,η y • x y)=((c+b:ℝ):ℂ) • (∫ y,η y • B x y) := by
      nth_rw 1 [hx']
      simpa only [Complex.ofReal_add] using continuum_test_pair_smul η hη (B x) ((c+b:ℝ):ℂ)
    rw [hh,continuumMolecular_shifted_test_split mol c (B x) η hη (by simpa using hη.oneElectron_memLp mol 0)] at h
    have htest : Integrable (fun y=>mol.oneElectron η y • B x y) :=
      memLp_one_iff_integrable.mp ((by simpa using hη.oneElectron_memLp mol 0 : MemLp (mol.oneElectron η) 2 volume).smul (Lp.memLp (B x)))
    have hηi := ((Lp.memLp (B x)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hη.smooth.continuous hη.compact
    have hbi : Integrable (fun y=>b • η y • B x y) := by simpa only [Complex.real_smul] using hηi.const_mul (b:ℂ)
    simp_rw [sub_smul,mul_smul]
    rw [integral_sub htest hbi,integral_smul]
    simp only [Complex.real_smul,Complex.ofReal_add,smul_eq_mul] at h ⊢
    linear_combination h
  have h0 : x=0 := by rw [hx',hu,smul_zero]
  exact sub_eq_zero.mp h0

theorem continuumMolecular_nonnegative_scaledLimit (mol : Molecule) (hn : 0 < mol.numNuclei)
    (b : ℝ) (hb : 0≤b) (c : ℝ) (B : ContinuumL2→L[ℂ] ContinuumL2) (hB : IsShiftedInverse mol c B)
    (f : ContinuumL2) :
    Tendsto (fun t=>continuumScaledResolvent B hB.isPositive.isSelfAdjoint (c+b) t f) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  continuumBoundedResolvent_threshold B hB.isPositive.isSelfAdjoint (c+b)
    (continuumMolecular_nonnegative_denominator_injective mol hn b hb c B hB) f

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuumPhysicalForm_resolvent_eq (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (c : ℝ) (hc : 1+2*‖W‖^2≤c)
    (B : ContinuumL2→L[ℂ] ContinuumL2) (hB : IsShiftedInverse mol c B)
    (E : ℂ) (hE : E.im≠0) (f : ContinuumL2) :
    continuumL2FormSolution (continuumRealCoulombForm continuumPhysicalH1Jet W E) f=
      continuumBoundedResolvent B hB.isPositive.isSelfAdjoint ((c:ℂ)+E) (continuum_shifted_nonreal c E hE) f := by
  let J := continuumPhysicalH1Jet none
  let T := continuumRealCoulombForm continuumPhysicalH1Jet W (-(c:ℂ))
  let A := continuumRealCoulombForm continuumPhysicalH1Jet W E
  let w := (c:ℂ)+E
  have hw : w.im≠0 := continuum_shifted_nonreal c E hE
  have hT := continuumRealCoulombForm_shifted_isUnit continuumPhysicalH1Jet W continuumPhysicalH1_norm_identity c hc
  have hEq := continuumRealCoulombForm_shifted_eq_B mol continuumPhysicalH1Jet W hW continuumPhysicalH1Gradient continuumPhysicalH1Representative c B hB hT
  have hA : IsUnit A := continuumRealCoulombForm_nonreal_isUnit mol _ W hW continuumPhysicalH1Gradient continuumPhysicalH1Representative continuumPhysicalH1_norm_identity E hE
  let x := (continuumDenominatorEquiv B hB.isPositive.isSelfAdjoint w hw).symm f
  have hx : continuumDenominator B w x=f := by unfold x continuumDenominatorEquiv;exact ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ _
  let v := Ring.inverse T (J.adjoint x)
  have hv : T v=J.adjoint x := by
    have h := congrArg (fun L : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1=>L (J.adjoint x)) (Ring.mul_inverse_cancel _ hT)
    exact h
  have hJv : J v=B x := by rw [hEq]; rfl
  have hAv : A v=J.adjoint f := by
    unfold A
    rw [continuumRealCoulombForm_shift continuumPhysicalH1Jet W c E]
    change T v-w • J.adjoint (J v)=J.adjoint f
    rw [hv,hJv,←map_smul,←map_sub]
    exact congrArg J.adjoint hx
  have hInv : Ring.inverse A (J.adjoint f)=v := by
    have h := congrArg (fun L : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1=>L v) (Ring.inverse_mul_cancel _ hA)
    change Ring.inverse A (A v)=v at h
    rwa [hAv] at h
  change J (Ring.inverse A (J.adjoint f))=_
  rw [hInv,hJv,←hx,continuumBoundedResolvent_on_denominator]

end MolecularGround
