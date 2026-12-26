module
public import MolecularGround.Analysis.ContinuumMatrixTestFamily
public import MolecularGround.Analysis.ContinuumAnalyticPathForm
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumMatrixPath_localIdentity
    (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ→ℂ)
    (R d B T : ℝ) (hR : 0<R) (hd : 0<d) (hB : 0≤B) (hT : 0≤T) (hdB : d*B≤1/4)
    (hθB : ∀ r,|θ r|≤B) (hτB : ∀ r,|r*deriv θ r|≤B) (hτT : ∀ r,|r*deriv θ r|≤T)
    (hflat : ∀ r≤R,θ r=0)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hE : AnalyticOnNhd ℂ E (continuumTDomain d)) (hReduced : (E 0).im≠0) :
    ∃ P : ℂ → ContinuumPhysicalH1 →L[ℂ] ContinuumPhysicalH1,
      AnalyticOnNhd ℂ P (continuumTDomain d) ∧
      (∀ z (A : ContinuumBoundedCoefficients),
        (∀ i j x,A.value i j x=mol.continuumTEntry (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r) (E z) R d z i j x) →
        P z=continuumTotalContourForm continuumPhysicalH1Jet W (E z) A) ∧
      ∀ f g : ContinuumAnalyticSource θ,
        ∀ᶠ z in 𝓝 (0:ℂ),continuumMatrixResolvent (P z) (f.distorted z) (g.distorted z)=
          continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W (E z)) f.physical g.physical := by
  have hτm : Measurable (fun r=>r*deriv θ r) := measurable_id.mul (hθ.continuous_deriv (by simp)).measurable
  have hτt : ∀ t∈Icc (0:ℝ) 1,∀ r,|0+t*(r*deriv θ r-0)|≤T := by
    intro t ht r
    rw [zero_add,sub_zero,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (hτT r) ht.1).trans (mul_le_of_le_one_left hT ht.2)
  have hcoeff (e : ℂ) : ∃ A : ℂ → ContinuumBoundedCoefficients,
      ∀ z i j x,(A z).value i j x=mol.continuumTEntry (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r) e R d z i j x := by
    obtain ⟨A,hA,_⟩ := mol.continuumTEntry_analyticFamily (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r)
      measurable_const hθ.continuous.measurable measurable_const hτm e R d B T hR hd hB hT hdB
      (fun r=>by simpa using hθB r) (fun r=>by simpa using hτB r) hτt hN
    exact ⟨A,hA⟩
  choose A hA using hcoeff
  obtain ⟨P,hP,hPa⟩ := mol.continuumTPath_analyticForm (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r)
    measurable_const hθ.continuous.measurable measurable_const hτm R d B T hR hd hB hT hdB
    (fun r=>by simpa using hθB r) (fun r=>by simpa using hτB r) hτt hN continuumPhysicalH1Jet W E hE
  refine ⟨P,hP,hPa,?_⟩
  have hN' : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
  have hDom0 : (0:ℂ)∈continuumTDomain d := by exact_mod_cast continuumTDomain_contains d hd 0 (by simp)
  have hP0 : IsUnit (P 0) := by
    have hz : ∀ i j x,(A (E 0) 0).value i j x=0 := by
      intro i j x
      rw [hA,mol.continuumTEntry_zeroProfile θ (fun r=>r*deriv θ r) (E 0) R d hR hd hN' i j x]
    rw [hPa 0 (A (E 0) 0) (hA _ _)]
    unfold continuumTotalContourForm
    rw [continuumCoefficientOperator_zero _ _ hz,add_zero]
    exact continuumPhysicalRealCoulombForm_nonreal mol W hW (E 0) hReduced
  let U := continuumTDomain d ∩ P ⁻¹' {M | IsUnit M} ∩ E ⁻¹' {e | e.im≠0}
  have hU' : IsOpen (continuumTDomain d ∩ P ⁻¹' {M | IsUnit M}) :=
    hP.continuousOn.isOpen_inter_preimage (continuumTDomain_open d) Units.isOpen
  have hU : IsOpen U := by
    have hEc : ContinuousOn E (continuumTDomain d ∩ P ⁻¹' {M | IsUnit M}) := hE.continuousOn.mono inter_subset_left
    apply hEc.isOpen_inter_preimage hU'
    exact Complex.continuous_im.isOpen_preimage _ isOpen_ne
  have h0 : (0:ℂ)∈U := ⟨⟨hDom0,hP0⟩,hReduced⟩
  intro f g
  have hFa := continuumMatrixResolvent_analytic hU (hP.mono (fun z hz=>hz.1.1)) (fun z hz=>hz.1.2)
    (f.analytic.mono (subset_univ _)) (g.analytic.mono (subset_univ _))
  let Q := fun z=>continuumRealCoulombForm continuumPhysicalH1Jet W (E z)
  have hQa : AnalyticOnNhd ℂ Q U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    unfold Q continuumRealCoulombForm
    exact ((differentiableAt_const _).sub ((hE z hz.1.1).differentiableAt.smul (differentiableAt_const _))).differentiableWithinAt
  have hGa := continuumMatrixResolvent_analytic hU hQa
    (fun z hz=>continuumPhysicalRealCoulombForm_nonreal mol W hW (E z) hz.2)
    (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _=>f.physical) U)
    (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _=>g.physical) U)
  have hC : Continuous (fun σ : ℝ=> -(σ:ℂ)*Complex.I) := by fun_prop
  have hNear := (hC.continuousAt (x:=(0:ℝ))).eventually (by simpa using hU.mem_nhds h0 :
    ∀ᶠ z in 𝓝 (-(0:ℂ)*Complex.I),z∈U)
  have hSmall : ∀ᶠ σ : ℝ in 𝓝 0, |σ| * T≤1/4 := by
    have hc : Continuous (fun σ : ℝ=>|σ| * T) := by fun_prop
    exact (hc.continuousAt (x:=(0:ℝ))).eventually (gt_mem_nhds (by simp : |(0:ℝ)| * T<1/4)) |>.mono (fun _ hs=>hs.le)
  have hRealEq : ∀ᶠ σ : ℝ in 𝓝 0,
      continuumMatrixResolvent (P (-(σ:ℂ)*Complex.I)) (f.distorted (-(σ:ℂ)*Complex.I)) (g.distorted (-(σ:ℂ)*Complex.I))-
        continuumMatrixResolvent (Q (-(σ:ℂ)*Complex.I)) f.physical g.physical=0 := by
    filter_upwards [hNear,hSmall,f.real_eq,g.real_eq] with σ hσ hs hf hg
    let z := -(σ:ℂ)*Complex.I
    have hEntry : ∀ i j x,(A (E z) z).value i j x=if R≤‖x‖ then
        mol.continuumComplexContourRaw (continuumRealWarpTheta θ σ) (continuumRealWarpTau θ σ) (E z) i j x else 0 := by
      intro i j x
      rw [hA,mol.continuumTEntry_realWarp θ (E z) R d σ hσ.1.1 i j x]
    have hPz := hPa z (A (E z) z) (hA _ _)
    have hUnit : IsUnit (continuumTotalContourForm continuumPhysicalH1Jet W (E z) (A (E z) z)) := hPz ▸ hσ.1.2
    change continuumMatrixResolvent (P z) (f.distorted z) (g.distorted z)-continuumMatrixResolvent (Q z) f.physical g.physical=0
    rw [hPz]
    apply sub_eq_zero.mpr
    exact mol.continuumRealWarp_matrix_eq W hW θ hθ σ T B R hR hT hB hs hθB hτT hflat hN' (E z)
      (A (E z) z) hEntry (continuumPhysicalRealCoulombForm_nonreal mol W hW _ hσ.2) hUnit f.physical g.physical _ _ hf hg
  have he := continuumMatrix_local_identity hU h0 (hFa.sub hGa) 0 hRealEq
  exact he.mono fun z hz=>sub_eq_zero.mp hz

end MolecularGround
