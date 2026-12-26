module
public import MolecularGround.Analysis.ContinuumSheetScalarLimit
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumSheetBallValue_real_form {R : ℝ} {ι : Type*} (p : ι → ContinuumSheetProfile R)
    (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hR : 0 < R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) (L : ℝ)
    (hFlat : ∀ j r,r<L → (p j).θ r=0) (z : ℂ) (hz₀ : 0 < z.im) (hz₁ : z.im < Real.pi) :
    let hQ : ∀ i,4*‖mol.position i‖+1≤R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    z∈continuumSheetBallDomain p mol W hR hQ →
    continuumSheetBallValue p mol W hR hQ g L z =
      continuumBallMultiplier L (continuumL2FormSolution
        (continuumRealCoulombForm continuumPhysicalH1Jet W (Complex.exp z)) g) := by
  intro hQ hz
  let q : ContinuumSheetProfile R := ⟨fun _=>0,R,0,0,0,le_rfl,le_rfl,Real.pi_pos,le_rfl,le_rfl,
    contDiff_const,by simp,by simp,by simp,by simp,by simp⟩
  have hEq := (continuumSheetBallValue_agrees p q mol hLC W Cpot hCpot hW hWkin hR hN g hg L hFlat z
    (by simpa [q] using hz₀) (by simpa [q] using hz₁) hz).2
  have hOp : q.operator mol W hR hQ (Complex.exp z)=continuumRealCoulombForm continuumPhysicalH1Jet W (Complex.exp z) :=
    mol.continuumContourOperator_zero W (Complex.exp z) R 0 hR le_rfl hQ
  have hS : q.solution mol W hR hQ g (Complex.exp z)=continuumL2FormSolution
    (continuumRealCoulombForm continuumPhysicalH1Jet W (Complex.exp z)) g := by unfold ContinuumSheetProfile.solution;rw [hOp]
  rw [hS] at hEq
  apply Lp.ext
  filter_upwards [hEq,continuumSheetBallValue_outside p mol W hR hQ g L z hz,
    continuumBallMultiplier_value_ae L (continuumL2FormSolution (continuumRealCoulombForm continuumPhysicalH1Jet W (Complex.exp z)) g)] with x hx ho hv
  rw [hv]
  by_cases hr : ‖x‖<L
  · rw [if_pos hr]
    exact hx hr rfl
  · rw [if_neg hr]
    exact ho (le_of_not_gt hr)

theorem continuumMatrix_ball_trunc_tendsto (f v : ContinuumL2) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n=>continuumMatrixBilinear f (continuumBallMultiplier (L n) v)) atTop
      (𝓝 (continuumMatrixBilinear f v)) := by
  let F := fun x : R3=>f x*v x
  have hF : Integrable F := memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp v))
  let G := fun n : ℕ=>(ball (0:R3) (L n)).indicator F
  have hEq (n : ℕ) : continuumMatrixBilinear f (continuumBallMultiplier (L n) v)=∫ x,G n x := by
    rw [continuumMatrixBilinear_apply]
    apply integral_congr_ae
    filter_upwards [continuumBallMultiplier_value_ae (L n) v] with x hx
    rw [hx]
    by_cases h : ‖x‖<L n
    · have hm : x∈ball (0:R3) (L n) := by simpa [mem_ball,dist_zero_right] using h
      simp [G,F,h,hm]
    · have hm : x∉ball (0:R3) (L n) := by simpa [mem_ball,dist_zero_right] using h
      simp [G,F,h,hm]
  have h := tendsto_integral_of_dominated_convergence (fun x=>‖F x‖)
    (fun n=>(hF.indicator measurableSet_ball).aestronglyMeasurable) hF.norm
    (fun n=>Eventually.of_forall fun x=>by
      change ‖(ball (0:R3) (L n)).indicator F x‖≤‖F x‖
      by_cases hm : x∈ball (0:R3) (L n)
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm,norm_zero]; exact norm_nonneg _)
    (Eventually.of_forall fun x=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [hL.eventually_gt_atTop ‖x‖] with n hn
      change F x=(ball (0:R3) (L n)).indicator F x
      have hm : x∈ball (0:R3) (L n) := by simpa [mem_ball,dist_zero_right] using hn
      rw [indicator_of_mem hm])
  rw [continuumMatrixBilinear_apply]
  exact h.congr' (Eventually.of_forall fun n=>(hEq n).symm)

end MolecularGround
