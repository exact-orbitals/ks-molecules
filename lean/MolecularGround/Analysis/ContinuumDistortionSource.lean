module
public import MolecularGround.Analysis.ContinuumAnalyticMultiplier
public import MolecularGround.Analysis.ContinuumRealDistortion
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumDistortionSourceFactor (m : ℕ) (θ : ℝ → ℝ) (z : ℂ) (x : R3) : ℂ :=
  Complex.exp (-(m:ℂ)*Complex.I*z*(θ ‖x‖:ℂ))

theorem continuumDistortionSourceFactor_measurable (m : ℕ) (θ : ℝ → ℝ) (hθ : Measurable θ) (z : ℂ) :
    Measurable (continuumDistortionSourceFactor m θ z) := by
  unfold continuumDistortionSourceFactor
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (hθ.comp measurable_norm)))

theorem continuumDistortionSourceFactor_bound (m : ℕ) (θ : ℝ → ℝ) (M : ℝ)
    (hM : 0≤M) (hθ : ∀ r,|θ r|≤M) (z : ℂ) (x : R3) :
    ‖continuumDistortionSourceFactor m θ z x‖≤Real.exp ((m:ℝ)*‖z‖*M) := by
  unfold continuumDistortionSourceFactor
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  apply (le_trans (le_abs_self _)) 
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_natCast,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hθ ‖x‖) (by positivity)

theorem continuumDistortionSourceFactor_entire (m : ℕ) (θ : ℝ → ℝ) (x : R3) :
    Differentiable ℂ (fun z=>continuumDistortionSourceFactor m θ z x) := by
  unfold continuumDistortionSourceFactor
  fun_prop

def continuumDistortionSourceMultiplier (m : ℕ) (θ : ℝ → ℝ) (M : ℝ)
    (hM : 0≤M) (hθm : Measurable θ) (hθ : ∀ r,|θ r|≤M) (z : ℂ) :
    ContinuumL2 →L[ℂ] ContinuumL2 :=
  continuumBoundedMultiplier (continuumDistortionSourceFactor m θ z) (Real.exp ((m:ℝ)*‖z‖*M))
     (Real.exp_nonneg _) (continuumDistortionSourceFactor_measurable m θ hθm z)
     (continuumDistortionSourceFactor_bound m θ M hM hθ z)

/-- The norm of the distorted test-source multiplier is analytic,
not merely weak pairing analyticity. -/
theorem continuumDistortionSourceMultiplier_analytic (m : ℕ) (θ : ℝ → ℝ) (M : ℝ)
    (hM : 0≤M) (hθm : Measurable θ) (hθ : ∀ r,|θ r|≤M) :
    AnalyticOnNhd ℂ (continuumDistortionSourceMultiplier m θ M hM hθm hθ) univ := by
  unfold continuumDistortionSourceMultiplier
  apply continuumAnalyticMultiplier_analyticOnNhd _ _ isOpen_univ _ (fun _=>Real.exp_nonneg _)
    (continuumDistortionSourceFactor_measurable m θ hθm)
    (continuumDistortionSourceFactor_bound m θ M hM hθ)
  intro c hc
  refine ⟨1,by norm_num,Real.exp ((m:ℝ)*(‖c‖+1)*M),Real.exp_nonneg _,?_,?_⟩
  · intro x
    exact (continuumDistortionSourceFactor_entire m θ x).differentiableOn
  · intro x z hz
    have hn : ‖z‖≤‖c‖+1 := by
      have h := norm_add_le (z-c) c
      rw [sub_add_cancel] at h
      have he : ‖z-c‖=1 := by simpa [mem_sphere,dist_eq_norm] using hz
      rw [he,add_comm] at h
      exact h
    apply (continuumDistortionSourceFactor_bound m θ M hM hθ z x).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) hM)

theorem continuumDistortionSource_analytic (m : ℕ) (θ : ℝ → ℝ) (M : ℝ)
    (hM : 0≤M) (hθm : Measurable θ) (hθ : ∀ r,|θ r|≤M) (f : ContinuumL2) :
    AnalyticOnNhd ℂ (fun z=>continuumDistortionSourceMultiplier m θ M hM hθm hθ z f) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z hz
  have h := continuumDistortionSourceMultiplier_analytic m θ M hM hθm hθ z hz
  exact (h.differentiableAt.clm_apply (differentiableAt_const f)).differentiableWithinAt

theorem continuumDistortionSource_ae (m : ℕ) (θ : ℝ → ℝ) (M : ℝ)
    (hM : 0≤M) (hθm : Measurable θ) (hθ : ∀ r,|θ r|≤M) (z : ℂ) (f : ContinuumL2) :
    (continuumDistortionSourceMultiplier m θ M hM hθm hθ z f : R3 → ℂ)=ᵐ[volume]
      fun x=>continuumDistortionSourceFactor m θ z x*f x :=
  continuumBoundedMultiplier_ae _ _ _ _ _ f

theorem continuumDistortionSourceFactor_realDistortion (m : ℕ) (θ : ℝ → ℝ) (σ r : ℝ)
    (x : R3) (hr : ‖x‖=r) :
    continuumDistortionSourceFactor m θ (-(σ:ℂ)*Complex.I) x=
      (Real.exp (-((m:ℝ)*σ*θ r)):ℂ) := by
  unfold continuumDistortionSourceFactor
  rw [hr,Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((m:ℂ)*σ*(θ r:ℂ))*Complex.I_sq

end MolecularGround
