module

public import MolecularGround.Analysis.ChainRule
public import MolecularGround.Analysis.ExteriorEstimate

/-! Uniform logarithmic derivative bounds for nonnegative configuration
eigenfunctions using a regularized reciprocal test. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "X" => EuclideanSpace ℝ ι

/-- The regularized reciprocal can be multiplied by a compact test
without any prior positivity lower bound on the eigenfunction. -/
theorem reciprocalTest_hasH1 {f : X → ℝ} {G : ι → X → ℝ} (hf : HasH1Gradient f G)
    (hf₀ : ∀ᵐ x, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) {a : X → ℝ} (ha : IsTest a) :
    HasH1Gradient (fun x => a x / (f x + ε))
      (fun i x => (partialDeriv i a x) / (f x + ε) - a x * G i x / (f x + ε)^2) := by
  obtain ⟨Φ,C,hΦ,hΦv,hΦd,hΦeq⟩ := exists_smooth_inv hε
  let ψ := fun t => Φ (t + ε)
  have hψ : ContDiff ℝ ∞ ψ := hΦ.comp (contDiff_id.add contDiff_const)
  have hψd (t : ℝ) : deriv ψ t = deriv Φ (t+ε) := by
    have h := ((hΦ.differentiable (by simp) _).hasDerivAt).comp t
      ((hasDerivAt_id t).add_const ε)
    simpa only [ψ,Function.comp_def,id_eq,mul_one] using h.deriv
  have hψD (t : ℝ) : |deriv ψ t| ≤ C := by rw [hψd]; exact hΦd _
  let v := fun x => ψ (f x)
  let d := fun i x => deriv ψ (f x) * G i x
  have hvM : AEStronglyMeasurable v volume := hψ.continuous.comp_aestronglyMeasurable
    hf.memLp.aestronglyMeasurable
  have hdM (i : ι) : AEStronglyMeasurable (d i) volume :=
    ((hψ.continuous_deriv (by simp)).comp_aestronglyMeasurable hf.memLp.aestronglyMeasurable).mul
      (hf.memLp_gradient i).aestronglyMeasurable
  have hvL : LocallyIntegrable v volume :=
    (locallyIntegrable_const C).mono hvM (.of_forall fun x =>
      (hΦv _).trans (le_abs_self C))
  have hdL (i : ι) : MemLp (d i) 2 volume := by
    refine ((hf.memLp_gradient i).norm.const_mul C).of_le (hdM i) (.of_forall fun x => ?_)
    change ‖deriv ψ (f x) * G i x‖ ≤ ‖C * ‖G i x‖‖
    rw [norm_mul, norm_mul, norm_norm, Real.norm_eq_abs (deriv ψ (f x)), Real.norm_eq_abs C]
    exact mul_le_mul_of_nonneg_right ((hψD _).trans (le_abs_self C)) (norm_nonneg _)
  have hw := (hf.weak_comp_deriv hψ hψD).smul hvL
    (fun i => (hdL i).locallyIntegrable (by norm_num)) ha.smooth
  have hvCut {b : X → ℝ} (hb : IsTest b) : MemLp (fun x => b x • v x) 2 volume := by
    refine (hb.memLp.const_mul C).of_le (hb.smooth.continuous.aestronglyMeasurable.smul hvM)
      (.of_forall fun x => ?_)
    change ‖b x • v x‖ ≤ ‖C*b x‖
    rw [norm_smul, norm_mul, mul_comm ‖C‖, Real.norm_eq_abs (v x),Real.norm_eq_abs C]
    exact mul_le_mul_of_nonneg_left ((hΦv _).trans (le_abs_self C)) (norm_nonneg _)
  obtain ⟨K,hK⟩ := ha.compact.exists_bound_of_continuous ha.smooth.continuous
  have hdCut (i : ι) : MemLp (fun x => a x • d i x) 2 volume := by
    refine ((hdL i).const_mul K).of_le
      (ha.smooth.continuous.aestronglyMeasurable.smul (hdM i)) (.of_forall fun x => ?_)
    change ‖a x • d i x‖ ≤ ‖K*d i x‖
    rw [norm_smul, norm_mul K]
    exact mul_le_mul_of_nonneg_right ((hK x).trans (Real.le_norm_self K)) (norm_nonneg (d i x))
  have hav : HasH1Gradient (fun x => a x • v x)
      (fun i x => a x • d i x + partialDeriv i a x • v x) :=
    ⟨hvCut ha, fun i => (hdCut i).add (hvCut (ha.partialDeriv i)), hw⟩
  have he : (fun x => a x / (f x+ε)) =ᵐ[volume] fun x => a x • v x := by
    filter_upwards [hf₀] with x hx
    rw [show v x = (f x + ε)⁻¹ from (hΦeq _ (le_add_of_nonneg_left hx)).1,smul_eq_mul,div_eq_mul_inv]
  have hDeriv (i : ι) : (fun x => partialDeriv i a x / (f x+ε) - a x * G i x/(f x+ε)^2) =ᵐ[volume]
      fun x => a x • d i x + partialDeriv i a x • v x := by
    filter_upwards [hf₀] with x hx
    have h := hΦeq _ (le_add_of_nonneg_left hx)
    simp only [d,v,ψ,hψd,h.1,h.2,smul_eq_mul,div_eq_mul_inv]
    ring
  have hH := hav.congr_ae he
  refine ⟨hH.memLp,fun i => (hH.memLp_gradient i).ae_eq (hDeriv i).symm,fun η hη i => ?_⟩
  rw [hH.weak η hη i]
  exact congrArg Neg.neg (integral_congr_ae ((hDeriv i).mono fun x hx => congrArg (fun t : ℝ => η x • t) hx)).symm


/-- A regularized logarithmic derivative multiplied by a compact test
belongs to L², even before the uniform energy estimate is applied. -/
theorem weightedReciprocalGradient_memLp {f : X → ℝ} {G : ι → X → ℝ}
    (hf : HasH1Gradient f G) (hf₀ : ∀ᵐ x, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε)
    {χ : X → ℝ} (hχ : IsTest χ) (i : ι) :
    MemLp (fun x => χ x * G i x / (f x+ε)) 2 volume := by
  obtain ⟨K,hK⟩ := hχ.compact.exists_bound_of_continuous hχ.smooth.continuous
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hme := hf.memLp.aestronglyMeasurable
  refine ((hf.memLp_gradient i).const_mul (K/ε)).of_le
    ((hχ.smooth.continuous.aestronglyMeasurable.mul
      (hf.memLp_gradient i).aestronglyMeasurable).div₀
      (hme.add aestronglyMeasurable_const)) ?_
  filter_upwards [hf₀] with x hx
  have hεx : 0 < f x + ε := hε.trans_le (le_add_of_nonneg_left hx)
  change ‖χ x * G i x / (f x+ε)‖ ≤ ‖(K/ε)*G i x‖
  calc
    _ = (‖χ x‖ * ‖G i x‖) / (f x+ε) := by
      rw [norm_div,norm_mul,Real.norm_of_nonneg hεx.le]
    _ ≤ (K * ‖G i x‖) / (f x+ε) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)) hεx.le
    _ ≤ (K * ‖G i x‖) / ε :=
      div_le_div_of_nonneg_left (mul_nonneg hK₀ (norm_nonneg _)) hε
        (le_add_of_nonneg_left hx)
    _ = _ := by rw [norm_mul, Real.norm_of_nonneg (div_nonneg hK₀ hε.le)]; ring

/-- The uniform logarithmic gradient bound uses only local L¹ control of
the coefficient in the physical weak equation. -/
theorem reciprocalLogGradient_bound {f V : X → ℝ} {G : ι → X → ℝ}
    (hf : HasH2Laplacian f G (fun x => V x * f x)) (hV : LocallyIntegrable V volume)
    (hf₀ : ∀ᵐ x, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) {χ : X → ℝ} (hχ : IsTest χ) :
    (∑ i, ∫ x, (χ x * G i x / (f x+ε))^2) ≤
      4 * (∑ i, ∫ x, (partialDeriv i χ x)^2) + 2 * ∫ x, |V x| * (χ x)^2 := by
  let a := fun x => χ x * χ x
  have ha : IsTest a := ⟨hχ.smooth.mul hχ.smooth, hχ.compact.mul_right⟩
  let ζ := fun x => a x / (f x+ε)
  let dζ := fun i x => partialDeriv i a x / (f x+ε) - a x * G i x / (f x+ε)^2
  let z := fun i x => χ x * G i x / (f x+ε)
  have hζ : HasH1Gradient ζ dζ := reciprocalTest_hasH1 hf.hasH1Gradient hf₀ hε ha
  have hz (i : ι) : MemLp (z i) 2 volume :=
    weightedReciprocalGradient_memLp hf.hasH1Gradient hf₀ hε hχ i
  have hzI (i : ι) : Integrable (fun x => (z i x)^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using (hz i).integrable_norm_pow two_ne_zero
  have hχI (i : ι) : Integrable (fun x => (partialDeriv i χ x)^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (hχ.partialDeriv i).memLp.integrable_norm_pow two_ne_zero
  have hCross (i : ι) : Integrable (fun x => 2 * partialDeriv i χ x * z i x) :=
    by convert (L2Limit.integrable_smul (hχ.partialDeriv i).memLp (hz i)).const_mul 2 using 1
       funext x
       simp only [smul_eq_mul]
       ring
  have hGrad (i : ι) :
      (∫ x, ⟪G i x,dζ i x⟫_ℝ) = (∫ x, 2 * partialDeriv i χ x * z i x) - ∫ x, (z i x)^2 := by
    rw [← integral_sub (hCross i) (hzI i)]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp only [Real.inner_apply, dζ]
    rw [show partialDeriv i a x = 2 * χ x * partialDeriv i χ x by
      rw [partialDeriv_mul (hχ.smooth.differentiable (by simp) x)
        (hχ.smooth.differentiable (by simp) x)]; ring]
    simp only [z,a,div_eq_mul_inv,mul_pow,inv_pow]
    ring
  have hI := hf.integral_inner_gradient hζ
  simp_rw [hGrad] at hI
  simp only [Finset.sum_sub_distrib, Real.inner_apply] at hI
  have hVn : LocallyIntegrable (fun x => ‖V x‖) volume := fun x => (hV x).norm
  have hVabs := hVn.integrable_smul_left_of_hasCompactSupport ha.smooth.continuous ha.compact
  have hVabs' : Integrable (fun x => |V x| * χ x ^ 2) := by
    simpa only [a, smul_eq_mul, Real.norm_eq_abs, sq, mul_comm (χ _ * χ _)] using hVabs
  have hP : (∫ x, V x * f x * ζ x) ≤ ∫ x, |V x| * χ x^2 := by
    have hI' := L2Limit.integrable_smul hf.memLp_laplacian hζ.memLp
    refine integral_mono_ae hI' hVabs' ?_
    filter_upwards [hf₀] with x hx
    have hεx : 0 < f x+ε := hε.trans_le (le_add_of_nonneg_left hx)
    have hs : 0 ≤ f x / (f x+ε) := div_nonneg hx hεx.le
    have hs' : f x / (f x+ε) ≤ 1 := (div_le_one hεx).mpr (le_add_of_nonneg_right hε.le)
    calc
      _ = V x * (f x/(f x+ε)) * χ x^2 := by simp only [ζ,a,div_eq_mul_inv]; ring
      _ ≤ |V x| * 1 * χ x^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_abs_self _) hs' hs (abs_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have hC (i : ι) : (∫ x, 2 * partialDeriv i χ x * z i x) ≤
      2 * (∫ x, (partialDeriv i χ x)^2) + (1/2) * ∫ x, (z i x)^2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hχI i).const_mul 2) ((hzI i).const_mul (1/2))]
    exact integral_mono (hCross i) (((hχI i).const_mul 2).add ((hzI i).const_mul (1/2)))
      (fun x => by nlinarith only [sq_nonneg (2 * partialDeriv i χ x - z i x)])
  have hC' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hC i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hC'
  change (∑ i, ∫ x, (z i x)^2) ≤ _
  linarith only [hI,hC',hP]

end MolecularGround.Fractional.ReciprocalCrossing
