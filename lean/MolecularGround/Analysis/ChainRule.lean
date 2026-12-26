module

public import MolecularGround.Analysis.Products
public import MolecularGround.Analysis.SecondOrder

/-!
# The chain rule for weak gradients

If `f` is in `H¹` and `Φ` is a smooth function with bounded derivative, then `Φ ∘ f` has the weak
gradient that the chain rule gives (`HasH1Gradient.weak_comp`). `exists_smooth_inv` gives such a
function that is `1 / t` for `t ≥ δ`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
/-- A Lipschitz function that is zero at zero respects limits in `L²`. -/
lemma L2Limit.comp_lipschitz {α : Type*} [MeasureSpace α] {K : Set α} {u : ℕ → α → F} {f : α → F}
    (h : L2Limit K u f) {Φ : F → ℝ} {C : NNReal} (hΦ : LipschitzWith C Φ) (h0 : Φ 0 = 0) :
    L2Limit K (fun k x => Φ (u k x)) fun x => Φ (f x) where
  memLp k := hΦ.comp_memLp h0 (h.memLp k)
  memLp_limit := hΦ.comp_memLp h0 h.memLp_limit
  tendsto := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h.tendsto
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun k => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hΦ.comp_memLp h0 (h.memLp k)).sub
        (hΦ.comp_memLp h0 h.memLp_limit)).aestronglyMeasurable
        (ae_of_all _ fun x => hΦ.norm_sub_le _ _) _
  eq_zero k x hx := by rw [h.eq_zero k x hx, h0]
  limit_eq_zero := h.limit_eq_zero.mono fun x hx hx' => by rw [hx hx', h0]

/-- **The chain rule** for a smooth function with bounded derivative. -/
theorem HasH1Gradient.weak_comp [CompleteSpace F] {f : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F} (h : HasH1Gradient f g) {Φ : F → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {C : ℝ} (hC : ∀ y, ‖fderiv ℝ Φ y‖ ≤ C) :
    HasWeakGradient (fun x => Φ (f x)) fun i x => fderiv ℝ Φ (f x) (g i x) := by
  intro η hη i
  obtain ⟨u, hu, h0, h1, -, -, -, hae⟩ := h.exists_smoothing
  have hη' := hη.partialDeriv i
  have hd : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
  have hL : LipschitzWith C.toNNReal fun y => Φ y - Φ 0 :=
    lipschitzWith_of_nnNorm_fderiv_le ((hΦ.differentiable (by simp)).sub_const _) fun y => by
      rw [fderiv_sub_const]
      exact NNReal.le_toNNReal_of_coe_le (hC y)
  have hk : ∀ k, ∫ x, partialDeriv i η x • (Φ (u k x) - Φ 0) =
      -∫ x, η x • fderiv ℝ Φ (u k x) (partialDeriv i (u k) x) := fun k => by
    refine (hasWeakGradient_of_contDiff ((hΦ.comp (hu k)).sub contDiff_const) η hη i).trans ?_
    congr 2; ext x
    have h2 : HasFDerivAt (fun y => Φ (u k y)) (fderiv ℝ Φ (u k x) ∘L fderiv ℝ (u k) x) x :=
      (hΦ.differentiable (by simp) _).hasFDerivAt.comp x
        ((hu k).differentiable (by simp) x).hasFDerivAt
    simp only [partialDeriv, Function.comp_apply, fderiv_sub_const, h2.fderiv,
      ContinuousLinearMap.comp_apply]
  have l1 := (h0.mono_univ.comp_lipschitz hL (sub_self _)).tendsto_integral_smul hη'.memLp
  have l2 := ((h1 i).mono_univ.clm_tendsto
    (fun k => (hd.comp (hu k).continuous).aestronglyMeasurable) (fun k x => hC _)
    (hae.mono fun x hx => (hd.tendsto _).comp hx)).tendsto_integral_smul hη.memLp
  have h2 := tendsto_nhds_unique l1 (l2.neg.congr fun k => (hk k).symm)
  have h3 := hasWeakGradient_of_contDiff (contDiff_const (c := Φ 0)) η hη i
  have i1 : Integrable fun x => partialDeriv i η x • (Φ (f x) - Φ 0) :=
    L2Limit.integrable_smul hη'.memLp (hL.comp_memLp (sub_self _) h.memLp)
  have i2 := (hη'.smooth.continuous.integrable_of_hasCompactSupport (μ := volume)
    hη'.compact).smul_const (Φ 0)
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans ((integral_add i1 i2).trans ?_)
  · simp only [smul_eq_mul]
    ring
  · rw [h2, h3]
    simp [partialDeriv]

/-- The chain rule for a function of one variable. -/
lemma HasH1Gradient.weak_comp_deriv {f : EuclideanSpace ℝ ι → ℝ} {g : ι → EuclideanSpace ℝ ι → ℝ}
    (h : HasH1Gradient f g) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {C : ℝ} (hC : ∀ t, |deriv Φ t| ≤ C) :
    HasWeakGradient (fun x => Φ (f x)) fun i x => deriv Φ (f x) * g i x := by
  simpa only [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm] using
    h.weak_comp hΦ fun t => by rw [← norm_deriv_eq_norm_fderiv]; exact hC t

/-- A smooth function that is `1 / t` for `t ≥ δ`. -/
lemma exists_smooth_inv {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ Φ ∧ (∀ t, |Φ t| ≤ C) ∧ (∀ t, |deriv Φ t| ≤ C) ∧
      ∀ t, δ ≤ t → Φ t = t⁻¹ ∧ deriv Φ t = -(t ^ 2)⁻¹ := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hin : b.rIn = δ / 4 := rfl
  have hout : b.rOut = δ / 2 := rfl
  let Φ : ℝ → ℝ := fun t => (1 - b t) * t⁻¹
  have h0 : ∀ t, |t| < δ / 4 → Φ =ᶠ[𝓝 t] fun _ => 0 := fun t ht => by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show t ∈ Metric.ball (0 : ℝ) (δ / 4) by
      simpa using ht)] with r hr
    simp only [Φ]
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hr), sub_self, zero_mul]
  have h1 : ∀ t, δ / 2 < |t| → Φ =ᶠ[𝓝 t] fun r => r⁻¹ := fun t ht => by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with r hr
    simp only [Φ]
    rw [b.zero_of_le_dist (by simpa using (le_of_lt hr)), sub_zero, one_mul]
  have hs : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : |t| < δ / 4
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 t ht)
    · have : t ≠ 0 := fun h => ht (by rw [h, abs_zero]; positivity)
      exact (contDiffAt_const.sub b.contDiff.contDiffAt).mul (contDiffAt_inv ℝ this)
  have hd1 : ∀ t, δ / 2 < |t| → deriv Φ t = -(t ^ 2)⁻¹ := fun t ht => by
    rw [(h1 t ht).deriv_eq, deriv_inv]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) (δ / 2)).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : ℝ) (δ / 2)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  refine ⟨Φ, max (max C C') (max (δ / 2)⁻¹ ((δ / 2) ^ 2)⁻¹), hs, fun t => ?_, fun t => ?_,
    fun t ht => ?_⟩
  · by_cases ht : δ / 2 < |t|
    · rw [(h1 t ht).eq_of_nhds, abs_inv]
      exact (inv_anti₀ (by positivity) ht.le).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC t (by simpa using ht)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · by_cases ht : δ / 2 < |t|
    · rw [hd1 t ht, abs_neg, abs_inv, abs_pow]
      exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ht.le 2)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hC' t (by simpa using ht)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · have h2 : δ / 2 < |t| := by
      rw [abs_of_pos (hδ.trans_le ht)]
      linarith
    exact ⟨(h1 t h2).eq_of_nhds, hd1 t h2⟩

end MolecularGround
