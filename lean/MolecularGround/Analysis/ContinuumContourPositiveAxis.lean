module
public import MolecularGround.Analysis.ContinuumMatrixZeroContour
public import MolecularGround.Analysis.ContinuumPhysicalPositiveMatrix
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumPositiveAngle (b t : ℝ) : ℝ := Real.arctan (t/b)
def continuumPositiveRadius (b t : ℝ) : ℝ := b*Real.sqrt (1+(t/b)^2)

theorem continuumPositiveEnergy_polar (b t : ℝ) (hb : 0<b) :
    continuumVerticalEnergy (b:ℂ) t=(continuumPositiveRadius b t:ℂ)*
      Complex.exp ((continuumPositiveAngle b t:ℂ)*Complex.I) := by
  have hsq : 0<Real.sqrt (1+(t/b)^2) := Real.sqrt_pos.2 (by positivity)
  apply Complex.ext
  · unfold continuumVerticalEnergy continuumPositiveRadius continuumPositiveAngle
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,
      mul_zero,zero_mul,sub_zero,zero_sub,add_zero,Complex.exp_re,Complex.mul_im,mul_one,Real.exp_zero,one_mul]
    rw [Real.cos_arctan]
    field_simp
  · unfold continuumVerticalEnergy continuumPositiveRadius continuumPositiveAngle
    simp only [Complex.add_im,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,
      mul_zero,zero_mul,sub_zero,zero_sub,zero_add,add_zero,Complex.exp_im,Complex.mul_im,mul_one,Real.exp_zero,one_mul]
    rw [Real.sin_arctan]
    field_simp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumContour_positive_upper (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A d B θend α₀ b : ℝ) (hR : 0<R) (hRA : R≤A) (hd : 0<d) (hB : 1≤B) (hdB : d*B≤1/4)
    (hb : 0<b) (hθend : 0<θend) (hθend' : 2*θend<Real.pi)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hθB : ∀ r,|θ r|≤B) (hτ : ∀ r,|r*deriv θ r|≤1)
    (hα₀ : 0<α₀) (hα₀' : α₀<Real.pi) :
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 hR (by norm_num) hQ hτ
    let s := continuumTestSource θ hθ B 1 R hR (by linarith) (by norm_num) hθB hτ hleft
    ∀ᶠ t in 𝓝[>] (0:ℝ), IsUnit (T (continuumVerticalEnergy (b:ℂ) t)) ∧
      ∀ i j,continuumMatrixResolvent (T (continuumVerticalEnergy (b:ℂ) t))
        ((s i).distorted 1) ((s j).distorted 1)=
        continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W (continuumVerticalEnergy (b:ℂ) t))
          (continuumTestPhysical R hR i) (continuumTestPhysical R hR j) := by
  intro hQ T s
  have hc : Continuous (continuumPositiveAngle b) := Real.continuous_arctan.comp (continuous_id.div_const b)
  have hzero : continuumPositiveAngle b 0=0 := by simp [continuumPositiveAngle]
  have hlim := hc.continuousAt (x:=(0:ℝ)).tendsto
  rw [hzero] at hlim
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ),continuumPositiveAngle b t<Real.pi-2*θend :=
    (hlim.eventually (gt_mem_nhds (sub_pos.mpr hθend'))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall,self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht hpos
  let ρ := continuumPositiveRadius b t
  let α := continuumPositiveAngle b t
  have hρ : 0<ρ := by unfold ρ continuumPositiveRadius; positivity
  have hα : 0<α := by
    unfold α continuumPositiveAngle
    exact Real.arctan_pos.mpr (div_pos (show 0<t from hpos) hb)
  have he : continuumVerticalEnergy (b:ℂ) t=(ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I) :=
    continuumPositiveEnergy_polar b t hb
  have hUnit : IsUnit (continuumRealCoulombForm continuumPhysicalH1Jet W (continuumVerticalEnergy (b:ℂ) t)) := by
    apply continuumRealCoulombForm_nonreal_isUnit mol _ W hW continuumPhysicalH1Gradient continuumPhysicalH1Representative continuumPhysicalH1_norm_identity
    simpa [continuumVerticalEnergy,Complex.mul_im] using (show 0<t from hpos).ne'
  have hComp := mol.continuumContour_matrix_compare hLC W Cpot hCpot hW hWkin (fun _=>0) θ contDiff_const hθ
    R R A d B 0 θend α₀ α ρ 1 (by norm_num) hR le_rfl hRA hd hB hdB hρ hN (by simp) hleft
    (by simp) hright (fun _=>by simp;linarith) hθB (by simp) hτ hα₀ hα₀'
    (by simpa using hα) (by dsimp [α] at ht ⊢;linarith) (by nlinarith) (by dsimp [α] at ht ⊢;linarith)
  dsimp only at hComp
  rw [Molecule.continuumContourOperator_zero,←he] at hComp
  obtain ⟨hT,hEq⟩ := hComp hUnit
  refine ⟨hT,?_⟩
  intro i j
  have h := hEq i j
  rw [continuumZeroTestSource_endpoint,continuumZeroTestSource_endpoint] at h
  exact h.symm

end MolecularGround
