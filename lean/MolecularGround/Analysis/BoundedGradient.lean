module

public import MolecularGround.Analysis.ChainRule
public import MolecularGround.Analysis.Limits

/-!
# Functions in `H¹` with bounded gradient

Let `f ≥ 0` be in `H¹`. If its weak gradient `g` is bounded, then `f` has a Lipschitz representative
(`HasH1Gradient.exists_lipschitz`). If `|gᵢ|² ≤ 4 f tᵢ` with integrable `tᵢ`, and `f` is integrable,
then `√f` is in `H¹` (`HasH1Gradient.sqrt`). A function has only one weak gradient
(`HasH1Gradient.gradient_ae_eq`).
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Convolution

public section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
  {g : ι → EuclideanSpace ℝ ι → ℝ} {C : ℝ}

/-- The norm of a derivative is at most the sum of the partial derivatives. -/
private lemma norm_fderiv_le_sum (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ u x‖ ≤ ∑ i, |partialDeriv i u x| := by
  refine opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have h1 : fderiv ℝ u x v = ∑ i, v i * partialDeriv i u x := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
    simp [partialDeriv]
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

/-- **A Lipschitz representative.** -/
theorem HasH1Gradient.exists_lipschitz (h : HasH1Gradient f g)
    (hg : ∀ i, ∃ C, ∀ᵐ x, |g i x| ≤ C) : ∃ f' K, f' =ᵐ[volume] f ∧ LipschitzWith K f' := by
  choose C hC using hg
  obtain ⟨u, hu, -, -, -, -, hu1, hut⟩ := h.exists_smoothing
  set K : NNReal := (∑ i, C i).toNNReal
  have h1 : ∀ k, LipschitzWith K (u k) := fun k =>
    lipschitzWith_of_nnNorm_fderiv_le ((hu k).differentiable (by simp)) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact ((norm_fderiv_le_sum _ x).trans (Finset.sum_le_sum fun i _ => hu1 i _ (hC i) k x)).trans
        (Real.le_coe_toNNReal _)
  set s := {x | Tendsto (fun k => u k x) atTop (𝓝 (f x))}
  have h2 : LipschitzOnWith K f s := LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    le_of_tendsto (hx.dist hy) (.of_forall fun k => (h1 k).dist_le_mul x y)
  obtain ⟨f', hf', he⟩ := h2.extend_real
  exact ⟨f', K, hut.mono fun x hx => (he hx).symm, hf'⟩

lemma HasH1Gradient.congr_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v v' : EuclideanSpace ℝ ι → F} {w : ι → EuclideanSpace ℝ ι → F} (h : HasH1Gradient v w)
    (hv : v' =ᵐ[volume] v) : HasH1Gradient v' w :=
  ⟨h.memLp.ae_eq hv.symm, h.memLp_gradient, fun η hη i => by
    rw [← h.weak η hη i]
    exact integral_congr_ae (hv.mono fun x hx => by simp only [hx])⟩

/-- A function in `H¹` has only one weak gradient. -/
lemma HasH1Gradient.gradient_ae_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f f' : EuclideanSpace ℝ ι → F} {g g' : ι → EuclideanSpace ℝ ι → F}
    (h : HasH1Gradient f g) (h' : HasH1Gradient f' g') (hf : f =ᵐ[volume] f') (i : ι) :
    g i =ᵐ[volume] g' i :=
  ae_eq_of_integral_contDiff_smul_eq ((h.memLp_gradient i).locallyIntegrable one_le_two)
    ((h'.memLp_gradient i).locallyIntegrable one_le_two) fun η h1 h2 => by
      rw [← neg_inj, ← h.weak η ⟨h1, h2⟩, ← h'.weak η ⟨h1, h2⟩]
      exact integral_congr_ae (hf.mono fun x hx => by simp only [hx])

/-- The derivative of the smooth function `(ε² + y²)^{1/4}`. -/
private lemma hasDerivAt_softRoot {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (fun y => √√(ε ^ 2 + y ^ 2)) (y / (2 * √(ε ^ 2 + y ^ 2) * √√(ε ^ 2 + y ^ 2))) y := by
  have h1 : 0 < √(ε ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  convert (((hasDerivAt_pow 2 y).const_add (ε ^ 2)).sqrt (by positivity)).sqrt h1.ne' using 1
  field_simp
  ring

/-- **The root of a function in `H¹`.** -/
theorem HasH1Gradient.sqrt (h : HasH1Gradient f g) (hfi : Integrable f) (hf : ∀ᵐ x, 0 ≤ f x)
    {t : ι → EuclideanSpace ℝ ι → ℝ} (ht : ∀ i, Integrable (t i))
    (hgt : ∀ i, ∀ᵐ x, g i x ^ 2 ≤ 4 * (f x * t i x)) :
    HasH1Gradient (fun x => √(f x)) fun i x => g i x / (2 * √(f x)) := by
  have hm := h.memLp.aestronglyMeasurable
  have hmi := fun i => (h.memLp_gradient i).aestronglyMeasurable
  have hms : AEStronglyMeasurable (fun x => √(f x)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hm
  have hq : ∀ i, ∀ᵐ x, |g i x| ≤ 2 * √(f x) * √(t i x) := fun i => by
    filter_upwards [hf, hgt i] with x hx hx'
    refine (Real.abs_le_sqrt hx').trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hx, ← mul_assoc]
    norm_num
  have hts : ∀ i, MemLp (fun x => √(t i x)) 2 volume := fun i => by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable (ht i).aestronglyMeasurable)).2 ?_
    simpa only [Real.sq_sqrt'] using (ht i).pos_part
  refine ⟨?_, fun i => ?_, fun η hη i => ?_⟩
  · refine (memLp_two_iff_integrable_sq hms).2 (hfi.congr ?_)
    filter_upwards [hf] with x hx
    rw [Real.sq_sqrt hx]
  · refine (hts i).mono ((hmi i).div₀ (hms.const_mul 2)) ?_
    filter_upwards [hq i] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (t i x)), abs_div,
      abs_of_nonneg (by positivity : 0 ≤ 2 * √(f x))]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by rwa [mul_comm])
  -- The chain rule for `(ε² + f²)^{1/4}`, and `ε → 0`.
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Φ : ℝ → ℝ → ℝ := fun ε y => √√(ε ^ 2 + y ^ 2) with hΦ
  have hΦd : ∀ k y, deriv (Φ (ε k)) y = y / (2 * √(ε k ^ 2 + y ^ 2) * Φ (ε k) y) := fun k y =>
    (hasDerivAt_softRoot (hε k) y).deriv
  have hΦs : ∀ k, ContDiff ℝ ∞ (Φ (ε k)) := fun k => by
    have h1 : ∀ y, 0 < ε k ^ 2 + y ^ 2 := fun y => by have := hε k; positivity
    exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun y => (h1 y).ne').sqrt fun y =>
      (Real.sqrt_pos.2 (h1 y)).ne'
  have hs : ∀ k y, 0 < √(ε k ^ 2 + y ^ 2) ∧ |y| ≤ √(ε k ^ 2 + y ^ 2) ∧ ε k ≤ √(ε k ^ 2 + y ^ 2) :=
    fun k y => ⟨Real.sqrt_pos.2 (by have := hε k; positivity), Real.abs_le_sqrt (by
      nlinarith [hε k]), Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])⟩
  have hη1 := hη.partialDeriv i
  have iη1 : Integrable (partialDeriv i η) :=
    hη1.smooth.continuous.integrable_of_hasCompactSupport hη1.compact
  have key := fun k => h.weak_comp_deriv (hΦs k) (C := 1 / (2 * √(ε k))) (fun y => by
    obtain ⟨h1, h2, h3⟩ := hs k y
    have h4 := Real.sqrt_pos.2 h1
    rw [hΦd, abs_div, abs_of_pos (by positivity : 0 < 2 * √(ε k ^ 2 + y ^ 2) * Φ (ε k) y),
      div_le_div_iff₀ (by positivity) (by have := hε k; positivity), one_mul]
    have h5 := Real.sqrt_le_sqrt h3
    have h6 := mul_le_mul h2 h5 (Real.sqrt_nonneg _) h1.le
    simp only [hΦ]
    linarith) η hη i
  have l1 : Tendsto (fun k => ∫ x, partialDeriv i η x • Φ (ε k) (f x)) atTop
      (𝓝 (∫ x, partialDeriv i η x • √(f x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |partialDeriv i η x| * (1 + |f x|))
      (fun k => hη1.smooth.continuous.aestronglyMeasurable.smul
        ((hΦs k).continuous.comp_aestronglyMeasurable hm)) ?_ (fun k => ae_of_all _ fun x => ?_) ?_
    · simp only [mul_add, mul_one]
      exact iη1.abs.add (L2Limit.integrable_smul hη1.memLp.abs h.memLp.abs)
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
      have h1 := abs_nonneg (f x)
      have h2 : ε k ^ 2 ≤ 1 := pow_le_one₀ (hε k).le (hε1 k)
      have h3 : (1 : ℝ) ≤ (1 + |f x|) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [sq_abs (f x)]
    · filter_upwards [hf] with x hx
      have h1 : Continuous fun ε => Φ ε (f x) := by fun_prop
      have h2 := (h1.tendsto 0).comp hε0
      simp only [hΦ, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hx] at h2
      exact h2.const_smul _
  have l2 : Tendsto (fun k => ∫ x, η x • (deriv (Φ (ε k)) (f x) * g i x)) atTop
      (𝓝 (∫ x, η x • (g i x / (2 * √(f x))))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |η x| * √(t i x))
      (fun k => hη.smooth.continuous.aestronglyMeasurable.smul
        ((((hΦs k).continuous_deriv (by simp)).comp_aestronglyMeasurable hm).mul (hmi i)))
      (L2Limit.integrable_smul hη.memLp.abs (hts i)) (fun k => ?_) ?_
    · filter_upwards [hf, hq i] with x hx hx'
      obtain ⟨h1, h2, -⟩ := hs k (f x)
      have h4 := Real.sqrt_pos.2 h1
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg hx] at h2
      rw [hΦd, norm_mul, norm_div, Real.norm_of_nonneg hx, Real.norm_of_nonneg
        (by positivity : 0 ≤ 2 * √(ε k ^ 2 + f x ^ 2) * Φ (ε k) (f x)), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      have h5 := mul_le_mul h2 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) h1.le
      calc f x * |g i x| ≤ f x * (2 * √(f x) * √(t i x)) := mul_le_mul_of_nonneg_left hx' hx
        _ = 2 * √(t i x) * (f x * √(f x)) := by ring
        _ ≤ 2 * √(t i x) * (√(ε k ^ 2 + f x ^ 2) * Φ (ε k) (f x)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    · filter_upwards [hf, hq i] with x hx hx'
      refine Tendsto.const_smul ?_ _
      rcases hx.eq_or_lt with h0 | h0
      · have h1 : g i x = 0 := by simpa [← h0] using hx'
        simp [h1]
      · have h1 : ContinuousAt (fun ε => f x / (2 * √(ε ^ 2 + f x ^ 2) * Φ ε (f x)) * g i x) 0 := by
          refine (continuousAt_const.div (by fun_prop) ?_).mul continuousAt_const
          simp only [hΦ]
          positivity
        have h2 : f x / (2 * √(0 ^ 2 + f x ^ 2) * Φ 0 (f x)) * g i x = g i x / (2 * √(f x)) := by
          have h3 := Real.sqrt_pos.2 h0
          simp only [hΦ, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hx]
          field_simp
        simp only [hΦd]
        exact h2 ▸ h1.tendsto.comp hε0
  exact tendsto_nhds_unique l1 (l2.neg.congr fun k => (key k).symm)

end MolecularGround
