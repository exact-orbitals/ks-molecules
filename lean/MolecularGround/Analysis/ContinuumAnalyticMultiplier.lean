module

public import MolecularGround.Analysis.ContinuumMultiplierDerivative
public import MolecularGround.Analysis.ContinuumScalarTaylorUniform

open MeasureTheory Filter Set Metric
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Uniform scalar Taylor remainder proves differentiability in the norm
of the L² multiplication operator (not merely weak analyticity). -/
theorem continuumMultiplier_hasDerivAt (a : ℂ→R3→ℂ) (c : ℂ) (d : R3→ℂ)
    (B : ℂ→ℝ) (D C δ : ℝ) (hB : ∀ z,0≤B z) (hD : 0≤D) (hC : 0≤C) (hδ : 0<δ)
    (ha : ∀ z,Measurable (a z)) (hd : Measurable d) (haB : ∀ z x,‖a z x‖≤B z)
    (hdB : ∀ x,‖d x‖≤D)
    (hTaylor : ∀ z,‖z-c‖≤δ → ∀ x,‖a z x-a c x-(z-c)*d x‖≤C*‖z-c‖^2) :
    HasDerivAt (fun z => continuumBoundedMultiplier (a z) (B z) (hB z) (ha z) (haB z))
      (continuumBoundedMultiplier d D hD hd hdB) c := by
  rw [hasDerivAt_iff_tendsto]
  have hZ : Tendsto (fun z : ℂ => C*‖z-c‖) (𝓝 c) (𝓝 0) := by
    have ht : Continuous (fun z : ℂ => C*‖z-c‖) := by fun_prop
    have ht' : ContinuousAt (fun z : ℂ => C*‖z-c‖) c := ht.continuousAt
    simpa using ht'.tendsto
  apply squeeze_zero' _ _ hZ
  · exact Eventually.of_forall (fun z => by positivity)
  · filter_upwards [Metric.ball_mem_nhds c hδ] with z hz
    have hz' : ‖z-c‖≤δ := (by simpa [Metric.mem_ball,dist_eq_norm] using hz : ‖z-c‖<δ).le
    have h := continuumMultiplier_affine_remainder (a z) (a c) d (B z) (B c) D (C*‖z-c‖^2)
      (hB z) (hB c) hD (by positivity) (ha z) (ha c) hd (haB z) (haB c) hdB (z-c) (hTaylor z hz')
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (norm_nonneg (z-c)))
    by_cases he : ‖z-c‖=0
    · simp [he]
    · exact h'.trans_eq (by field_simp [he] <;> ring)

/-- Measurability of the pointwise derivative follows by a single fixed
sequence of nonzero complex increments, independently of the physical x. -/
theorem continuumScalarFamily_deriv_measurable (a : ℂ → R3 → ℂ) (c : ℂ)
    (ha : ∀ z,Measurable (a z)) (hd : ∀ x,DifferentiableAt ℂ (fun z=>a z x) c) :
    Measurable (fun x=>deriv (fun z=>a z x) c) := by
  let t : ℕ → ℂ := fun n=>(((n+1:ℝ)⁻¹:ℝ):ℂ)
  have ht : Tendsto t atTop (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall (fun n=>?_ )⟩
    · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      unfold t
      simpa only [Function.comp_def,one_div,Complex.ofReal_zero] using h
    · change t n≠0
      unfold t
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  let q := fun n x => (t n)⁻¹ * (a (c+t n) x-a c x)
  have hq (n : ℕ) : Measurable (q n) := measurable_const.mul ((ha _).sub (ha _))
  apply measurable_of_tendsto_metrizable hq
  apply tendsto_pi_nhds.2
  intro x
  simpa only [q,smul_eq_mul,Function.comp_def] using (hd x).hasDerivAt.tendsto_slope_zero.comp ht

/-- Uniform scalar analyticity on a closed disk and uniform
coefficients give operator-norm holomorphy at its center. -/
theorem continuumAnalyticMultiplier_center (a : ℂ → R3 → ℂ) (c : ℂ) (R M : ℝ)
    (hR : 0<R) (hM : 0≤M) (B : ℂ → ℝ) (hB : ∀ z,0≤B z)
    (ha : ∀ z,Measurable (a z)) (haB : ∀ z x,‖a z x‖≤B z)
    (hd : ∀ x,DifferentiableOn ℂ (fun z=>a z x) (closedBall c R))
    (hCircle : ∀ x z, z∈sphere c R → ‖a z x‖≤M) :
    DifferentiableAt ℂ (fun z=>continuumBoundedMultiplier (a z) (B z) (hB z) (ha z) (haB z)) c := by
  let d := fun x=>deriv (fun z=>a z x) c
  have hd₀ (x : R3) : DifferentiableAt ℂ (fun z=>a z x) c :=
    ((hd x).mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hdm : Measurable d := continuumScalarFamily_deriv_measurable a c ha hd₀
  have hdb (x : R3) : ‖d x‖≤M/R := continuumScalarDerivativeUniform (fun z=>a z x) c R M hR hM (hd x) (hCircle x)
  have ht (z : ℂ) (hz : ‖z-c‖≤R/2) (x : R3) : ‖a z x-a c x-(z-c)*d x‖≤(2*M/R^2)*‖z-c‖^2 :=
    continuumScalarTaylorUniform (fun w=>a w x) c z R M hR hM (hd x) (hCircle x) hz
  exact (continuumMultiplier_hasDerivAt a c d B (M/R) (2*M/R^2) (R/2) hB
    (by positivity) (by positivity) (by positivity) ha hdm haB hdb ht).differentiableAt

/-- Pointwise holomorphy and a uniform coefficient bound on each compact
parameter disk give analytic operator-norm dependence throughout an open
parameter neighborhood. -/
theorem continuumAnalyticMultiplier_analyticOnNhd (a : ℂ → R3 → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (B : ℂ → ℝ) (hB : ∀ z,0≤B z) (ha : ∀ z,Measurable (a z)) (haB : ∀ z x,‖a z x‖≤B z)
    (hLocal : ∀ c∈U,∃ R>0,∃ M≥0,
       (∀ x,DifferentiableOn ℂ (fun z=>a z x) (closedBall c R)) ∧
       (∀ x z,z∈sphere c R → ‖a z x‖≤M)) :
    AnalyticOnNhd ℂ (fun z=>continuumBoundedMultiplier (a z) (B z) (hB z) (ha z) (haB z)) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro c hc
  obtain ⟨R,hR,M,hM,hD,hC⟩ := hLocal c hc
  exact (continuumAnalyticMultiplier_center a c R M hR hM B hB ha haB hD hC).differentiableWithinAt

end MolecularGround
