module
public import MolecularGround.Analysis.ContinuumEdgeOuterBall
public import MolecularGround.Analysis.ContinuumSheetWeightedPairing
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumEdgeExpWeight_integrable (f : ContinuumL2) (κ : ℝ) (hκ : 0<κ)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume) :
    Integrable (fun x : R3=>Real.exp (3*κ*‖x‖/4)*‖f x‖) volume := by
  have hF : MemLp (fun x : R3=>Real.exp (κ*‖x‖)*‖f x‖) 2 volume := by
    apply (memLp_congr_ae (Eventually.of_forall fun x=>?_)).1 hf.norm
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h := memLp_one_iff_integrable.mp (hF.mul (continuumSheetExp_memLp (κ/4) (by positivity)))
  apply h.congr
  exact Eventually.of_forall fun x=>by
    change Real.exp (κ*‖x‖)*‖f x‖*Real.exp (-(κ/4)*‖x‖)=_
    rw [mul_comm (Real.exp (κ*‖x‖)*‖f x‖),←mul_assoc,←Real.exp_add]
    congr 2
    ring

theorem continuumEdgePairIntegral (f v w : ContinuumL2) (κ R₀ T I J M : ℝ)
    (hκ : 0<κ) (_hI : 0≤I) (hJ : 0≤J) (hM : 0≤M) (_hRT : R₀≤T)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume)
    (hIn : l2NormOn (ball 0 R₀) (fun x=>v x-w x)≤I)
    (hMid : ∀ᵐ x : R3,R₀≤‖x‖ → ‖x‖≤T → ‖v x-w x‖≤J)
    (hTail₁ : ∀ᵐ x : R3,T≤‖x‖ → ‖v x‖≤M*Real.exp (κ*‖x‖/2))
    (hTail₂ : ∀ᵐ x : R3,T≤‖x‖ → ‖w x‖≤M*Real.exp (κ*‖x‖/2)) :
    ‖continuumMatrixBilinear f v-continuumMatrixBilinear f w‖≤
      ‖f‖*I+(J+2*M*Real.exp (-κ*T/4))*(∫ x,Real.exp (3*κ*‖x‖/4)*‖f x‖) := by
  let y := v-w
  have hyae : (y:R3→ℂ)=ᵐ[volume] fun x=>v x-w x := Lp.coeFn_sub v w
  have hInner : ‖continuumBallMultiplier R₀ y‖≤I := by
    have hEq : ‖continuumBallMultiplier R₀ y‖=l2NormOn (ball 0 R₀) y := by
      apply le_antisymm
      · apply le_of_sq_le_sq _ (l2NormOn_nonneg _ _)
        rw [continuumBallMultiplier_normSq,l2NormOn_sq ((Lp.memLp y).restrict _)]
      · apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [continuumBallMultiplier_normSq,l2NormOn_sq ((Lp.memLp y).restrict _)]
    rw [hEq]
    unfold l2NormOn at *
    rwa [eLpNorm_congr_ae (ae_restrict_of_ae hyae)]
  have hI₀ := (continuumMatrixIntegral_bound f (continuumBallMultiplier R₀ y)).trans
    (mul_le_mul_of_nonneg_left hInner (norm_nonneg _))
  let S := {x : R3 | R₀≤‖x‖}
  let F := fun x : R3=>f x*y x
  let G := fun x : R3=>Real.exp (3*κ*‖x‖/4)*‖f x‖
  let B := J+2*M*Real.exp (-κ*T/4)
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hF : Integrable F := memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp y))
  have hF' : Integrable (fun x=>f x*(continuumBallMultiplier R₀ y) x) :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp (continuumBallMultiplier R₀ y)))
  have hEq : continuumMatrixBilinear f y-continuumMatrixBilinear f (continuumBallMultiplier R₀ y)=
      ∫ x,S.indicator F x := by
    rw [continuumMatrixBilinear_apply,continuumMatrixBilinear_apply,←integral_sub hF hF']
    apply integral_congr_ae
    filter_upwards [continuumBallMultiplier_value_ae R₀ y] with x hx
    change f x*y x-f x*(continuumBallMultiplier R₀ y) x=S.indicator F x
    rw [hx]
    by_cases h : ‖x‖<R₀
    · simp [h,indicator_of_notMem (show x∉S from not_le_of_gt h)]
    · simp [h,indicator_of_mem (show x∈S from le_of_not_gt h),F]
  have hG : Integrable G := continuumEdgeExpWeight_integrable f κ hκ hf
  have hTail : ‖continuumMatrixBilinear f y-continuumMatrixBilinear f (continuumBallMultiplier R₀ y)‖≤B*(∫ x,G x) := by
    rw [hEq]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [←integral_const_mul]
    apply integral_mono_ae (hF.indicator hS).norm (hG.const_mul B)
    filter_upwards [hMid,hTail₁,hTail₂,hyae] with x hm h1 h2 hy
    have hB : 0≤B := by unfold B;positivity
    have hGx : 0≤G x := by unfold G;positivity
    by_cases hx : x∈S
    · rw [indicator_of_mem hx]
      change ‖f x*y x‖≤B*G x
      rw [norm_mul,hy]
      by_cases hr : ‖x‖≤T
      · have hJ' : J*‖f x‖≤B*G x := by
          have hBJ : J≤B := le_add_of_nonneg_right (by positivity)
          have hG' : ‖f x‖≤G x := by unfold G;exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
          exact mul_le_mul hBJ hG' (norm_nonneg _) hB
        exact (mul_le_mul_of_nonneg_left (hm hx hr) (norm_nonneg _)).trans ((mul_comm _ _).le.trans hJ')
      · have hr' := le_of_not_ge hr
        have hn := (norm_sub_le (v x) (w x)).trans (add_le_add (h1 hr') (h2 hr'))
        have hE : Real.exp (κ*‖x‖/2)≤Real.exp (-κ*T/4)*Real.exp (3*κ*‖x‖/4) := by
          rw [←Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hr' hκ.le])
        have h' : ‖f x‖*(M*Real.exp (κ*‖x‖/2)+M*Real.exp (κ*‖x‖/2))≤
            (2*M*Real.exp (-κ*T/4))*G x := by
          have hh := mul_le_mul_of_nonneg_left hE (show 0≤2*M*‖f x‖ by positivity)
          unfold G
          nlinarith only [hh]
        exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
          (h'.trans (mul_le_mul_of_nonneg_right (by unfold B;linarith) hGx))
    · rw [indicator_of_notMem hx,norm_zero]
      exact mul_nonneg hB hGx
  have hY : continuumMatrixBilinear f v-continuumMatrixBilinear f w=continuumMatrixBilinear f y := by
    have hfv : Integrable (fun x=>f x*v x) := memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp v))
    have hfw : Integrable (fun x=>f x*w x) := memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp w))
    rw [continuumMatrixBilinear_apply,continuumMatrixBilinear_apply,continuumMatrixBilinear_apply,←integral_sub hfv hfw]
    apply integral_congr_ae
    filter_upwards [hyae] with x hx
    rw [hx,mul_sub]
  rw [hY]
  calc
    ‖continuumMatrixBilinear f y‖ = ‖continuumMatrixBilinear f (continuumBallMultiplier R₀ y)+
      (continuumMatrixBilinear f y-continuumMatrixBilinear f (continuumBallMultiplier R₀ y))‖ := by congr 1;abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hI₀ hTail)

end MolecularGround
