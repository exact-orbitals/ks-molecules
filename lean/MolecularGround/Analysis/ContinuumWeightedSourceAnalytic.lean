module
public import MolecularGround.Analysis.ContinuumDistortionSource
public import MolecularGround.Analysis.ContinuumRealWarpTailSource
public import MolecularGround.Analysis.ContinuumRealWarpAnalyticBase

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def continuumDistortionQPFactor (θ τ : ℝ→ℝ) (z : ℂ) (x : R3) : ℂ :=
  continuumComplexContourQP (z*(θ ‖x‖:ℂ)) (z*(τ ‖x‖:ℂ))

theorem continuumDistortionQPFactor_bound (θ τ : ℝ→ℝ) (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |τ r| ≤ T)
    (z : ℂ) (x : R3) :
    ‖continuumDistortionQPFactor θ τ z x‖ ≤ Real.exp (‖z‖*B)*(1+‖z‖*T) := by
  unfold continuumDistortionQPFactor
  rw [continuumComplexContourQP_norm]
  apply mul_le_mul
  · apply Real.exp_le_exp.mpr
    calc
      - (z*(θ ‖x‖:ℂ)).im ≤ |(z*(θ ‖x‖:ℂ)).im| := neg_le_abs _
      _ ≤ ‖z*(θ ‖x‖:ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ ‖z‖*B := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; gcongr; exact hθ _
  · calc
      ‖1+Complex.I*(z*(τ ‖x‖:ℂ))‖ ≤ ‖(1:ℂ)‖+‖Complex.I*(z*(τ ‖x‖:ℂ))‖ := norm_add_le _ _
      _ ≤ 1+‖z‖*T := by rw [norm_one,norm_mul,Complex.norm_I,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]; gcongr; exact hτ _
  · positivity
  · positivity

theorem continuumDistortionQPFactor_measurable (θ τ : ℝ→ℝ) (hθ : Measurable θ)
    (hτ : Measurable τ) (z : ℂ) : Measurable (continuumDistortionQPFactor θ τ z) := by
  unfold continuumDistortionQPFactor continuumComplexContourQP
  fun_prop

def continuumDistortionQPMultiplier (θ τ : ℝ→ℝ) (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hθm : Measurable θ) (hτm : Measurable τ)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |τ r| ≤ T) (z : ℂ) :
    ContinuumL2 →L[ℂ] ContinuumL2 :=
  continuumBoundedMultiplier (continuumDistortionQPFactor θ τ z)
    (Real.exp (‖z‖*B)*(1+‖z‖*T)) (by positivity)
    (continuumDistortionQPFactor_measurable θ τ hθm hτm z)
    (continuumDistortionQPFactor_bound θ τ B T hB hT hθ hτ z)

theorem continuumDistortionQPMultiplier_analytic (θ τ : ℝ→ℝ) (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hθm : Measurable θ) (hτm : Measurable τ)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |τ r| ≤ T) :
    AnalyticOnNhd ℂ (continuumDistortionQPMultiplier θ τ B T hB hT hθm hτm hθ hτ) univ := by
  unfold continuumDistortionQPMultiplier
  apply continuumAnalyticMultiplier_analyticOnNhd _ _ isOpen_univ _ (fun _=>by positivity)
    (continuumDistortionQPFactor_measurable θ τ hθm hτm)
    (continuumDistortionQPFactor_bound θ τ B T hB hT hθ hτ)
  intro c hc
  refine ⟨1,by norm_num,Real.exp ((‖c‖+1)*B)*(1+(‖c‖+1)*T),by positivity,?_,?_⟩
  · intro x
    apply Differentiable.differentiableOn
    unfold continuumDistortionQPFactor continuumComplexContourQP
    fun_prop
  · intro x z hz
    have hn : ‖z‖≤‖c‖+1 := by
      have h := norm_add_le (z-c) c
      rw [sub_add_cancel] at h
      have he : ‖z-c‖=1 := by simpa [mem_sphere,dist_eq_norm] using hz
      rw [he,add_comm] at h
      exact h
    apply (continuumDistortionQPFactor_bound θ τ B T hB hT hθ hτ z x).trans
    gcongr

theorem continuumDistortionQPMultiplier_ae (θ τ : ℝ→ℝ) (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hθm : Measurable θ) (hτm : Measurable τ)
    (hθ : ∀ r, |θ r| ≤ B) (hτ : ∀ r, |τ r| ≤ T) (z : ℂ) (f : ContinuumL2) :
    (continuumDistortionQPMultiplier θ τ B T hB hT hθm hτm hθ hτ z f : R3→ℂ)=ᵐ[volume]
      fun x=>continuumDistortionQPFactor θ τ z x*f x :=
  continuumBoundedMultiplier_ae _ _ _ _ _ f

end MolecularGround
