module
public import MolecularGround.Analysis.PairCrossJointAnalytic
public import MolecularGround.Analysis.PairPhasePole
open Filter Topology
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

/-- The regularized reciprocal-distance divided difference, written as
a rational expression of positive reciprocal norms. Unlike dslope,
this representation is transparently joint analytic at the collision-free
characteristic endpoint too. -/
def invNormDivDiff (T : ℝ) (a : (R3×R3)×ℝ) : ℝ :=
  let x := a.1.1
  let z := a.1.2
  let t := a.2
  let b := 1/‖x-t•z‖
  let c := 1/‖x-T•z‖
  (2*⟪x,z⟫_ℝ-(t+T)*‖z‖^2)*b^2*c^2/(b+c)

lemma invNormDivDiff_eq {x z : R3} {t T : ℝ}
    (ht : t≠T) (h1 : x-t•z≠0) (h2 : x-T•z≠0) :
    invNormDivDiff T ((x,z),t)=
      (1/‖x-t•z‖-1/‖x-T•z‖)/(t-T) := by
  let A := ‖x-t•z‖
  let B := ‖x-T•z‖
  have hA : 0<A := norm_pos_iff.2 h1
  have hB : 0<B := norm_pos_iff.2 h2
  have hsq : B^2-A^2=(t-T)*(2*⟪x,z⟫_ℝ-(t+T)*‖z‖^2) := by
    dsimp [A,B]
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
      real_inner_smul_right,real_inner_smul_right]
    ring
  have hsum : 0<A+B := by positivity
  have hsum' : 0<1/A+1/B := by positivity
  change (2*⟪x,z⟫_ℝ-(t+T)*‖z‖^2)*(1/A)^2*(1/B)^2/(1/A+1/B)=
    (1/A-1/B)/(t-T)
  have he : 2*⟪x,z⟫_ℝ-(t+T)*‖z‖^2=(B^2-A^2)/(t-T) := by
    rw [hsq,mul_div_cancel_left₀ _ (sub_ne_zero.2 ht)]
  rw [he]
  field_simp [hA.ne',hB.ne',hsum.ne',hsum'.ne',sub_ne_zero.2 ht]
  ring

lemma invNormDivDiff_analyticAt (T : ℝ) (a : (R3×R3)×ℝ)
    (h1 : a.1.1-a.2•a.1.2≠0) (h2 : a.1.1-T•a.1.2≠0) :
    AnalyticAt ℝ (invNormDivDiff T) a := by
  let b : (R3×R3)×ℝ→ℝ := fun y=>1/‖y.1.1-y.2•y.1.2‖
  let c : (R3×R3)×ℝ→ℝ := fun y=>1/‖y.1.1-T•y.1.2‖
  have hb : AnalyticAt ℝ b a := analyticAt_invNorm_joint _ _ _ h1
  have hp : AnalyticAt ℝ (fun y : (R3×R3)×ℝ=>(y.1,T)) a := by
    exact ((ContinuousLinearMap.fst ℝ (R3×R3) ℝ).analyticAt a).prod analyticAt_const
  have hc : AnalyticAt ℝ c a :=
    AnalyticAt.comp (f:=fun y : (R3×R3)×ℝ=>(y.1,T))
      (g:=fun y : (R3×R3)×ℝ=>1/‖y.1.1-y.2•y.1.2‖)
      (analyticAt_invNorm_joint _ _ _ h2) hp
  have hA (i : Fin 3) : AnalyticAt ℝ (fun y : (R3×R3)×ℝ=>y.1.1 i) a := by
    let L : ((R3×R3)×ℝ)→L[ℝ]ℝ :=
      (EuclideanSpace.proj i).comp ((ContinuousLinearMap.fst ℝ R3 R3).comp (ContinuousLinearMap.fst ℝ (R3×R3) ℝ))
    exact L.analyticAt _
  have hB (i : Fin 3) : AnalyticAt ℝ (fun y : (R3×R3)×ℝ=>y.1.2 i) a := by
    let L : ((R3×R3)×ℝ)→L[ℝ]ℝ :=
      (EuclideanSpace.proj i).comp ((ContinuousLinearMap.snd ℝ R3 R3).comp (ContinuousLinearMap.fst ℝ (R3×R3) ℝ))
    exact L.analyticAt _
  have hin : AnalyticAt ℝ (fun y : (R3×R3)×ℝ=>⟪y.1.1,y.1.2⟫_ℝ) a := by
    convert (Finset.analyticAt_sum Finset.univ (fun i _=>(hA i).mul (hB i))) using 1
    funext y
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  have hz : AnalyticAt ℝ (fun y : (R3×R3)×ℝ=>‖y.1.2‖^2) a := by
    convert (Finset.analyticAt_sum Finset.univ (fun i _=>(hB i).pow 2)) using 1
    funext y
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Finset.sum_apply,Pi.pow_apply]

    apply Finset.sum_congr rfl
    intro i hi
    simp [Real.norm_eq_abs,sq_abs]
  have ht : AnalyticAt ℝ (fun y : (R3×R3)×ℝ=>y.2) a :=
    (ContinuousLinearMap.snd ℝ (R3×R3) ℝ).analyticAt _
  have hsum : b a+c a≠0 := by
    dsimp [b,c]
    have hA := norm_pos_iff.2 h1
    have hB := norm_pos_iff.2 h2
    exact (add_pos (one_div_pos.2 hA) (one_div_pos.2 hB)).ne'
  exact ((((analyticAt_const (v:=(2:ℝ))).mul hin).sub
    ((ht.add analyticAt_const).mul hz)).mul (hb.pow 2) |>.mul (hc.pow 2)).div (hb.add hc) hsum

end MolecularGround
