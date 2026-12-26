module
public import MolecularGround.Analysis.ContinuumContourPositiveAxis
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumContour_imaginary_ray (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A d B θend : ℝ) (hR : 0<R) (hRA : R≤A) (hd : 0<d) (hB : 1≤B) (hdB : d*B≤1/4)
    (hθend : 0<θend) (hθend' : θend<Real.pi/4)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hθB : ∀ r,|θ r|≤B) (hτ : ∀ r,|r*deriv θ r|≤1) :
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 hR (by norm_num) hQ hτ
    let s := continuumTestSource θ hθ B 1 R hR (by linarith) (by norm_num) hθB hτ hleft
    ∀ t : ℝ,0<t → IsUnit (T ((t:ℂ)*Complex.I)) ∧
      ∀ i j,continuumMatrixResolvent (T ((t:ℂ)*Complex.I))
        ((s i).distorted 1) ((s j).distorted 1)=
        continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W ((t:ℂ)*Complex.I))
          (continuumTestPhysical R hR i) (continuumTestPhysical R hR j) := by
  intro hQ T s t ht
  have hUnit : IsUnit (continuumRealCoulombForm continuumPhysicalH1Jet W ((t:ℂ)*Complex.I)) := by
    apply continuumRealCoulombForm_nonreal_isUnit mol _ W hW continuumPhysicalH1Gradient continuumPhysicalH1Representative continuumPhysicalH1_norm_identity
    simpa [Complex.mul_im] using ht.ne'
  have hπ := Real.pi_pos
  have hComp := mol.continuumContour_matrix_compare hLC W Cpot hCpot hW hWkin (fun _=>0) θ contDiff_const hθ
    R R A d B 0 θend (Real.pi/2) (Real.pi/2) t 1 (by norm_num) hR le_rfl hRA hd hB hdB ht hN (by simp) hleft
    (by simp) hright (fun _=>by simp;linarith) hθB (by simp) hτ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  dsimp only at hComp
  have he : (t:ℂ)*Complex.exp (((Real.pi/2:ℝ):ℂ)*Complex.I)=(t:ℂ)*Complex.I := by simp [Complex.exp_mul_I]
  rw [Molecule.continuumContourOperator_zero,he] at hComp
  obtain ⟨hT,hEq⟩ := hComp hUnit
  refine ⟨hT,?_⟩
  intro i j
  have h := hEq i j
  rw [continuumZeroTestSource_endpoint,continuumZeroTestSource_endpoint] at h
  exact h.symm

end MolecularGround
