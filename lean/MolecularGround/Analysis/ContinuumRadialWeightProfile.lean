module

public import MolecularGround.Analysis.ContinuumRadialNormDerivative

open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

def continuumRadialWeightCos (μ φ : ℝ→ℝ) (t : ℝ) : ℝ := Real.exp (2*μ t)*Real.cos (φ t)
def continuumRadialWeightSin (μ φ : ℝ→ℝ) (t : ℝ) : ℝ := -(Real.exp (2*μ t)*Real.sin (φ t))

theorem continuumRadialWeightCos_deriv (μ φ : ℝ→ℝ) (hm : Differentiable ℝ μ) (hp : Differentiable ℝ φ) (t : ℝ) :
    deriv (continuumRadialWeightCos μ φ) t =
      Real.exp (2*μ t)*(2*deriv μ t*Real.cos (φ t)-deriv φ t*Real.sin (φ t)) := by
  have hμ := (Real.hasDerivAt_exp (2*μ t)).comp t ((hm t).hasDerivAt.const_mul 2)
  have hφ := (Real.hasDerivAt_cos (φ t)).comp t (hp t).hasDerivAt
  have h := hμ.mul hφ
  change HasDerivAt (continuumRadialWeightCos μ φ) _ t at h
  rw [h.deriv]
  simp only [Function.comp_apply]
  ring

theorem continuumRadialWeightSin_deriv (μ φ : ℝ→ℝ) (hm : Differentiable ℝ μ) (hp : Differentiable ℝ φ) (t : ℝ) :
    deriv (continuumRadialWeightSin μ φ) t =
      -Real.exp (2*μ t)*(2*deriv μ t*Real.sin (φ t)+deriv φ t*Real.cos (φ t)) := by
  have hμ := (Real.hasDerivAt_exp (2*μ t)).comp t ((hm t).hasDerivAt.const_mul 2)
  have hφ := (Real.hasDerivAt_sin (φ t)).comp t (hp t).hasDerivAt
  have h := (hμ.mul hφ).neg
  change HasDerivAt (continuumRadialWeightSin μ φ) _ t at h
  rw [h.deriv]
  simp only [Function.comp_apply]
  ring

theorem continuumRadialWeight_boundedSmooth (μ φ : ℝ→ℝ)
    (hm : ContDiff ℝ ∞ μ) (hp : ContDiff ℝ ∞ φ)
    (R B M P : ℝ) (hR : 0<R) (hM : 0≤M) (hP : 0≤P)
    (hflatμ : ∀ t<R, μ t=μ 0) (hflatφ : ∀ t<R, φ t=φ 0)
    (hB : ∀ t, μ t≤B) (hμ : ∀ t, |deriv μ t|≤M) (hφ : ∀ t, |deriv φ t|≤P) :
    IsBoundedSmooth (fun x : R3 => continuumRadialWeightCos μ φ ‖x‖) ∧
    IsBoundedSmooth (fun x : R3 => continuumRadialWeightSin μ φ ‖x‖) := by
  let E := Real.exp (2*B)
  let D := E*(2*M+P)
  have hE : 0≤E := Real.exp_nonneg _
  have hD : 0≤D := by positivity
  have hExp (t : ℝ) : Real.exp (2*μ t)≤E := Real.exp_le_exp.mpr (by linarith [hB t])
  have hC (t : ℝ) : |continuumRadialWeightCos μ φ t|≤E := by
    unfold continuumRadialWeightCos
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (hExp t) (Real.abs_cos_le_one _) (abs_nonneg _) hE).trans_eq (mul_one E)
  have hS (t : ℝ) : |continuumRadialWeightSin μ φ t|≤E := by
    unfold continuumRadialWeightSin
    rw [abs_neg,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (hExp t) (Real.abs_sin_le_one _) (abs_nonneg _) hE).trans_eq (mul_one E)
  have hdc (t : ℝ) : |deriv (continuumRadialWeightCos μ φ) t|≤D := by
    rw [continuumRadialWeightCos_deriv μ φ (hm.differentiable (by simp)) (hp.differentiable (by simp)),abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    apply mul_le_mul (hExp t) _ (abs_nonneg _) hE
    have h1 := abs_sub (2*deriv μ t*Real.cos (φ t)) (deriv φ t*Real.sin (φ t))
    simp only [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at h1
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hμ t) (by norm_num : 0≤(2:ℝ))) (Real.abs_cos_le_one (φ t)) (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul (hφ t) (Real.abs_sin_le_one (φ t)) (abs_nonneg _) hP
    linarith
  have hds (t : ℝ) : |deriv (continuumRadialWeightSin μ φ) t|≤D := by
    rw [continuumRadialWeightSin_deriv μ φ (hm.differentiable (by simp)) (hp.differentiable (by simp)),abs_mul,abs_neg,abs_of_nonneg (Real.exp_nonneg _)]
    apply mul_le_mul (hExp t) _ (abs_nonneg _) hE
    have h1 := abs_add_le (2*deriv μ t*Real.sin (φ t)) (deriv φ t*Real.cos (φ t))
    simp only [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at h1
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hμ t) (by norm_num : 0≤(2:ℝ))) (Real.abs_sin_le_one (φ t)) (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul (hφ t) (Real.abs_cos_le_one (φ t)) (abs_nonneg _) hP
    linarith
  have hc : ContDiff ℝ ∞ (continuumRadialWeightCos μ φ) := by
    unfold continuumRadialWeightCos
    exact (Real.contDiff_exp.comp (contDiff_const.mul hm)).mul (Real.contDiff_cos.comp hp)
  have hs : ContDiff ℝ ∞ (continuumRadialWeightSin μ φ) := by
    unfold continuumRadialWeightSin
    exact ((Real.contDiff_exp.comp (contDiff_const.mul hm)).mul (Real.contDiff_sin.comp hp)).neg
  exact ⟨continuumRadialProfile_boundedSmooth _ hc R D E hR hD
      (fun t ht => by simp [continuumRadialWeightCos,hflatμ t ht,hflatφ t ht]) hdc hC,
    continuumRadialProfile_boundedSmooth _ hs R D E hR hD
      (fun t ht => by simp [continuumRadialWeightSin,hflatμ t ht,hflatφ t ht]) hds hS⟩

end MolecularGround
