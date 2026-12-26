module

public import MolecularGround.Analysis.Products

/-!
# The drift of a weight

For a smooth function `W` the drift `𝒜f = ∇W · ∇f + ½ ΔW f` is antisymmetric. Two integrals over
functions with compact support follow by parts:
`-∫ ⟨Δf, 𝒜f⟩ = ∫ W''[∇f, ∇f] - ¼ ∫ Δ²W |f|²` for `f` in `H²` (`HasH2Laplacian.integral_inner_drift`)
and `2 ∫ φ ⟨f, 𝒜f⟩ = -∫ (∇W · ∇φ) |f|²` for `f` in `H¹`. The second one holds for smooth `φ` and for
`φ = 1 / |y|`, where `y` is a relative position (`HasForce`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The drift `∇W · ∇f + ½ ΔW f` of a function `f` with the gradient `g`. -/
def drift (W : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → F)
    (g : ι → EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  ∑ i, partialDeriv i W x • g i x + (1 / 2 * Δ W x) • f x

variable {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F} {l : EuclideanSpace ℝ ι → F}
  {W φ : EuclideanSpace ℝ ι → ℝ}

lemma contDiff_drift (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (drift W f fun i => partialDeriv i f) :=
  (ContDiff.sum fun i _ => (contDiff_partialDeriv hW i).smul (contDiff_partialDeriv hf i)).add
    ((contDiff_const.mul (contDiff_laplacian hW)).smul hf)

lemma L2Limit.drift {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hW : ContDiff ℝ ∞ W)
    {u : ℕ → EuclideanSpace ℝ ι → F} {v : ι → ℕ → EuclideanSpace ℝ ι → F} (h0 : L2Limit K u f)
    (h1 : ∀ i, L2Limit K (v i) (g i)) :
    L2Limit K (fun k => MolecularGround.drift W (u k) fun i => v i k)
      (MolecularGround.drift W f g) :=
  (L2Limit.sum fun i _ => (h1 i).smul_continuous hK (contDiff_partialDeriv hW i).continuous).add
    (h0.smul_continuous hK (continuous_const.mul (contDiff_laplacian hW).continuous))

/-- `2 φ ⟨f, 𝒜f⟩ + (∇W · ∇φ) |f|²` is a sum of the divergence terms of the fields `φ ∂ᵢW |f|²`. -/
private lemma mul_inner_drift_eq (hW : ContDiff ℝ ∞ W) (hφ : ContDiff ℝ ∞ φ)
    (x : EuclideanSpace ℝ ι) :
    2 * (φ x * ⟪f x, drift W f g x⟫_ℝ) = -(fderiv ℝ φ x (∇ W x) * ‖f x‖ ^ 2) +
      ∑ i, (2 * (φ x * partialDeriv i W x * ⟪g i x, f x⟫_ℝ) +
        partialDeriv i (fun y => φ y * partialDeriv i W y) x * ‖f x‖ ^ 2) := by
  have hd : ∀ i, partialDeriv i (fun y => φ y * partialDeriv i W y) x =
      φ x * partialDeriv i (partialDeriv i W) x + partialDeriv i φ x * partialDeriv i W x :=
    fun i => partialDeriv_mul (hφ.differentiable (by simp) x)
      ((contDiff_partialDeriv hW i).differentiable (by simp) x) i
  have h1 : ∑ i, φ x * partialDeriv i (partialDeriv i W) x = φ x * Δ W x := by
    rw [laplacian_eq_sum_partialDeriv hW, Finset.mul_sum]
  have h2 : fderiv ℝ φ x (∇ W x) = ∑ i, partialDeriv i φ x * partialDeriv i W x := by
    simp only [fderiv_apply_eq_sum, gradient_apply, smul_eq_mul, mul_comm]
  have h3 : φ x * ⟪f x, drift W f g x⟫_ℝ = ∑ i, φ x * partialDeriv i W x * ⟪g i x, f x⟫_ℝ +
      1 / 2 * (φ x * Δ W x) * ‖f x‖ ^ 2 := by
    rw [drift, inner_add_right, inner_sum, mul_add, Finset.mul_sum, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by
        rw [real_inner_smul_right, real_inner_comm, mul_assoc]
    · ring
  simp only [hd]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    h1, h2, h3]
  ring

variable [CompleteSpace F]

/-! ## Potentials with a force -/

/-- `2 ∫ φ ⟨f, 𝒜f⟩ = -∫ (∇W · ∇φ) |f|²`, with integrals that converge. -/
structure HasForce (W : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → F)
    (g : ι → EuclideanSpace ℝ ι → F) (φ : EuclideanSpace ℝ ι → ℝ) : Prop where
  differentiableAt : ∀ᵐ x, DifferentiableAt ℝ φ x
  integrable : Integrable fun x => φ x * ⟪f x, drift W f g x⟫_ℝ
  integrable_force : Integrable fun x => fderiv ℝ φ x (∇ W x) * ‖f x‖ ^ 2
  integral_eq : 2 * ∫ x, φ x * ⟪f x, drift W f g x⟫_ℝ = -∫ x, fderiv ℝ φ x (∇ W x) * ‖f x‖ ^ 2

namespace HasForce

omit [CompleteSpace F]

lemma add {φ' : EuclideanSpace ℝ ι → ℝ} (h : HasForce W f g φ) (h' : HasForce W f g φ') :
    HasForce W f g fun x => φ x + φ' x := by
  have e : (fun x => fderiv ℝ (fun x => φ x + φ' x) x (∇ W x) * ‖f x‖ ^ 2) =ᵐ[volume]
      fun x => fderiv ℝ φ x (∇ W x) * ‖f x‖ ^ 2 + fderiv ℝ φ' x (∇ W x) * ‖f x‖ ^ 2 := by
    filter_upwards [h.differentiableAt, h'.differentiableAt] with x h1 h2
    rw [fderiv_fun_add h1 h2, add_apply, add_mul]
  refine ⟨?_, ?_, (h.integrable_force.add h'.integrable_force).congr e.symm, ?_⟩
  · filter_upwards [h.differentiableAt, h'.differentiableAt] with x h1 h2 using h1.add h2
  · simp only [add_mul]
    exact h.integrable.add h'.integrable
  · simp only [add_mul]
    rw [integral_congr_ae e, integral_add h.integrable h'.integrable,
      integral_add h.integrable_force h'.integrable_force, mul_add, h.integral_eq, h'.integral_eq]
    ring

lemma const_mul (h : HasForce W f g φ) (c : ℝ) : HasForce W f g fun x => c * φ x := by
  have e : (fun x => fderiv ℝ (fun x => c * φ x) x (∇ W x) * ‖f x‖ ^ 2) =ᵐ[volume]
      fun x => c * (fderiv ℝ φ x (∇ W x) * ‖f x‖ ^ 2) := by
    filter_upwards [h.differentiableAt] with x h1
    rw [fderiv_const_mul h1, smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨?_, ?_, (h.integrable_force.const_mul c).congr e.symm, ?_⟩
  · filter_upwards [h.differentiableAt] with x h1 using h1.const_mul c
  · simp only [mul_assoc]
    exact h.integrable.const_mul c
  · simp only [mul_assoc]
    rw [integral_congr_ae e, integral_const_mul, integral_const_mul, mul_left_comm, h.integral_eq]
    ring

lemma zero : HasForce W f g fun _ => 0 := by
  constructor <;> simp

lemma sum {κ : Type*} {s : Finset κ} {φ : κ → EuclideanSpace ℝ ι → ℝ}
    (h : ∀ k ∈ s, HasForce W f g (φ k)) : HasForce W f g fun x => ∑ k ∈ s, φ k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end HasForce

section Smooth

variable (hc : HasCompactSupport f) (h : HasH1Gradient f g) (hW : ContDiff ℝ ∞ W)

include hc h hW

/-- Smooth functions have a force. -/
lemma HasForce.of_contDiff (hφ : ContDiff ℝ ∞ φ) : HasForce W f g φ := by
  obtain ⟨K, hK, u, -, h0, h1, -⟩ := h.exists_smoothing_compact hc
  have hA := (h0.drift hK hW h1).memLp_limit
  have hf := fun i => contDiff_partialDeriv hW i
  have hi1 : Integrable fun x => φ x * ⟪f x, drift W f g x⟫_ℝ :=
    h0.integrable_mul_inner hK hφ.continuous hA
  have hi2 : Integrable fun x => fderiv ℝ φ x (∇ W x) * ‖f x‖ ^ 2 := by
    have hcont : Continuous fun x => fderiv ℝ φ x (∇ W x) := by
      simp only [fderiv_apply_eq_sum, gradient_apply]
      exact continuous_finsetSum _ fun i _ =>
        (hf i).continuous.smul (contDiff_partialDeriv hφ i).continuous
    simpa only [real_inner_self_eq_norm_sq] using h0.integrable_mul_inner hK hcont h0.memLp_limit
  have hi3 : ∀ i, Integrable fun x => φ x * partialDeriv i W x * ⟪g i x, f x⟫_ℝ := fun i =>
    (h1 i).integrable_mul_inner hK (hφ.continuous.mul (hf i).continuous) h0.memLp_limit
  have hi4 : ∀ i, Integrable fun x => partialDeriv i (fun y => φ y * partialDeriv i W y) x *
      ‖f x‖ ^ 2 := fun i => by
    simpa only [real_inner_self_eq_norm_sq] using h0.integrable_mul_inner hK
      (contDiff_partialDeriv (hφ.mul (hf i)) i).continuous h0.memLp_limit
  refine ⟨ae_of_all _ (hφ.differentiable (by simp)), hi1, hi2, ?_⟩
  have hi5 : ∀ i, Integrable fun x => 2 * (φ x * partialDeriv i W x * ⟪g i x, f x⟫_ℝ) +
      partialDeriv i (fun y => φ y * partialDeriv i W y) x * ‖f x‖ ^ 2 := fun i =>
    ((hi3 i).const_mul 2).add (hi4 i)
  rw [← integral_const_mul]
  simp only [mul_inner_drift_eq hW hφ]
  have hi2' : Integrable fun x => -(fderiv ℝ φ x (∇ W x) * ‖f x‖ ^ 2) := hi2.neg
  rw [integral_add hi2' (integrable_finsetSum _ fun i _ => hi5 i), integral_neg,
    integral_finsetSum _ fun i _ => hi5 i]
  simp only [add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_add ((hi3 i).const_mul 2) (hi4 i), integral_const_mul,
    h.integral_partialDeriv_mul_sq_compact hc (hφ.mul (hf i)) i]
  ring

/-- The inverse of the length of a relative position has a force. The proof replaces `1 / |y|` by
`(|y|² + ε)^(-1/2)` and uses Hardy's inequality for the limit. -/
lemma HasForce.of_relative {ℓ : EuclideanSpace ℝ ι →L[ℝ] R3} {σ : Fin 3 → ι} (hσ : IsRelative ℓ σ)
    (c : R3) : HasForce W f g fun x => ‖ℓ x - c‖⁻¹ := by
  obtain ⟨K, hK, u, -, h0, h1, -⟩ := h.exists_smoothing_compact hc
  have hA := (h0.drift hK hW h1).memLp_limit
  have hH := (h.hardy hσ c).1
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let s : ℝ → EuclideanSpace ℝ ι → ℝ := fun e x => √(‖ℓ x - c‖ ^ 2 + e)
  -- The derivative of `(|y|² + e)^(-1/2)`.
  have hder : ∀ e x, 0 < ‖ℓ x - c‖ ^ 2 + e → HasFDerivAt (fun x => (s e x)⁻¹)
      ((-(s e x ^ 3)⁻¹) • (innerSL ℝ (ℓ x - c)).comp ℓ) x := by
    intro e x hx
    have hs : √(‖ℓ x - c‖ ^ 2 + e) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have h2 := hasFDerivAt_normSq_comp (ℓ := ℓ) (c := c) (x := x) (ψ := fun t => (√(t + e))⁻¹)
      ((((hasDerivAt_id _).add_const e).sqrt hx.ne').fun_inv hs)
    refine h2.congr_fderiv ?_
    congr 1
    simp only [s, id]
    field_simp
  have hs0 : ∀ x, s 0 x = ‖ℓ x - c‖ := fun x => by simp [s, Real.sqrt_sq]
  have hpos : ∀ k x, 0 < ‖ℓ x - c‖ ^ 2 + ε k := fun k x =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (hε k)
  have hsm : ∀ k, ContDiff ℝ ∞ fun x => (s (ε k) x)⁻¹ := fun k =>
    ((contDiff_normSq_sub.add contDiff_const).sqrt fun x => (hpos k x).ne').inv
      fun x => (Real.sqrt_pos.2 (hpos k x)).ne'
  have hF := fun k => HasForce.of_contDiff hc h hW (hsm k)
  have hle : ∀ k x, ‖ℓ x - c‖ ≤ s (ε k) x := fun k x =>
    Real.le_sqrt_of_sq_le (by linarith [hε k])
  have hst : ∀ x, Tendsto (fun k => s (ε k) x) atTop (𝓝 ‖ℓ x - c‖) := by
    intro x
    have h2 : Tendsto (fun k => ‖ℓ x - c‖ ^ 2 + ε k) atTop (𝓝 (‖ℓ x - c‖ ^ 2)) := by
      simpa using hεt.const_add (‖ℓ x - c‖ ^ 2)
    have h3 := (Real.continuous_sqrt.tendsto _).comp h2
    rwa [Real.sqrt_sq (norm_nonneg _)] at h3
  -- A bound for the forces.
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, f x ≠ 0 → ‖ℓ (∇ W x)‖ ≤ M := by
    have hcont : Continuous fun x => ℓ (∇ W x) := by
      refine ℓ.continuous.comp ?_
      exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hW.continuous_fderiv (by simp))
    obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨M, fun x hx => hM x (subset_tsupport f hx)⟩
  have hbound : ∀ k x, ℓ x - c ≠ 0 →
      ‖fderiv ℝ (fun x => (s (ε k) x)⁻¹) x (∇ W x) * ‖f x‖ ^ 2‖ ≤
        M * ‖‖ℓ x - c‖⁻¹ • f x‖ ^ 2 := by
    intro k x hx
    by_cases hfx : f x = 0
    · simp [hfx]
    have hy : 0 < ‖ℓ x - c‖ := norm_pos_iff.2 hx
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hfx)
    have h2 : |⟪ℓ x - c, ℓ (∇ W x)⟫_ℝ| ≤ ‖ℓ x - c‖ * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM x hfx) hy.le)
    have h3 : (s (ε k) x ^ 3)⁻¹ ≤ (‖ℓ x - c‖ ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hy.le (hle k x) 3)
    have h4 : 0 ≤ s (ε k) x := Real.sqrt_nonneg _
    rw [(hder _ x (hpos k x)).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg h4, norm_smul, abs_norm, norm_inv,
      mul_pow, abs_pow]
    calc _ ≤ (‖ℓ x - c‖ ^ 3)⁻¹ * (‖ℓ x - c‖ * M) * ‖f x‖ ^ 2 := by gcongr
      _ = M * ((‖ℓ x - c‖⁻¹) ^ 2 * ‖f x‖ ^ 2) := by field_simp
  have hlim : ∀ᵐ x, Tendsto (fun k => fderiv ℝ (fun x => (s (ε k) x)⁻¹) x (∇ W x) * ‖f x‖ ^ 2)
      atTop (𝓝 (fderiv ℝ (fun x => ‖ℓ x - c‖⁻¹) x (∇ W x) * ‖f x‖ ^ 2)) := by
    filter_upwards [hσ.ae_ne c] with x hx
    simp only [(hder _ x (hpos _ x)).fderiv, (hasFDerivAt_norm_inv hx).fderiv, smul_apply,
      smul_eq_mul]
    exact ((((hst x).pow 3).inv₀ (by positivity)).neg.mul_const _).mul_const _
  have hbi : Integrable fun x => M * ‖‖ℓ x - c‖⁻¹ • f x‖ ^ 2 :=
    ((memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).1 hH).const_mul M
  have hbound' : ∀ k, ∀ᵐ x, ‖fderiv ℝ (fun x => (s (ε k) x)⁻¹) x (∇ W x) * ‖f x‖ ^ 2‖ ≤
      M * ‖‖ℓ x - c‖⁻¹ • f x‖ ^ 2 := fun k => (hσ.ae_ne c).mono fun x hx => hbound k x hx
  have hdom := integrable_inner_of_memLp hH.norm hA.norm
  have hdom_le : ∀ k, ∀ᵐ x, ‖(s (ε k) x)⁻¹ * ⟪f x, drift W f g x⟫_ℝ‖ ≤
      ⟪‖‖ℓ x - c‖⁻¹ • f x‖, ‖drift W f g x‖⟫_ℝ := by
    intro k
    filter_upwards [hσ.ae_ne c] with x hx
    have hy : 0 < ‖ℓ x - c‖ := norm_pos_iff.2 hx
    have h2 : (s (ε k) x)⁻¹ ≤ ‖ℓ x - c‖⁻¹ := inv_anti₀ hy (hle k x)
    have h3 : (0 : ℝ) ≤ (s (ε k) x)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg h3, norm_smul, norm_inv, norm_norm, real_inner_eq_re_inner]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    calc _ ≤ ‖ℓ x - c‖⁻¹ * (‖f x‖ * ‖drift W f g x‖) := by
          gcongr
          exact abs_real_inner_le_norm _ _
      _ = _ := by ring
  have hlim' : ∀ᵐ x, Tendsto (fun k => (s (ε k) x)⁻¹ * ⟪f x, drift W f g x⟫_ℝ) atTop
      (𝓝 (‖ℓ x - c‖⁻¹ * ⟪f x, drift W f g x⟫_ℝ)) := by
    filter_upwards [hσ.ae_ne c] with x hx
    exact ((hst x).inv₀ (by simpa using hx)).mul_const _
  have t1 := tendsto_integral_of_dominated_convergence _
    (fun k => (hF k).integrable.aestronglyMeasurable) hdom hdom_le hlim'
  have t2 := tendsto_integral_of_dominated_convergence _
    (fun k => (hF k).integrable_force.aestronglyMeasurable) hbi hbound' hlim
  refine ⟨(hσ.ae_ne c).mono fun x hx => (hasFDerivAt_norm_inv hx).differentiableAt, ?_, ?_, ?_⟩
  · refine hdom.mono' (aestronglyMeasurable_of_tendsto_ae _
      (fun k => (hF k).integrable.aestronglyMeasurable) hlim') ?_
    filter_upwards [hlim', ae_all_iff.2 hdom_le] with x h2 h3
    exact le_of_tendsto h2.norm (Eventually.of_forall h3)
  · refine hbi.mono' (aestronglyMeasurable_of_tendsto_ae _
      (fun k => (hF k).integrable_force.aestronglyMeasurable) hlim) ?_
    filter_upwards [hlim, ae_all_iff.2 hbound'] with x h2 h3
    exact le_of_tendsto h2.norm (Eventually.of_forall h3)
  · have t3 := t1.const_mul 2
    simp only [(hF _).integral_eq] at t3
    exact tendsto_nhds_unique t3 t2.neg

end Smooth

/-! ## The square of the gradient -/

section Commutator

variable (hW : ContDiff ℝ ∞ W)

include hW

private lemma integral_inner_drift_of_isTest (hf : IsTest f) :
    -∫ x, ⟪Δ f x, drift W f (fun i => partialDeriv i f) x⟫_ℝ =
      ∑ i, ∑ j, (∫ x, ⟪partialDeriv i (partialDeriv j W) x • partialDeriv i f x,
        partialDeriv j f x⟫_ℝ) - 1 / 4 * ∫ x, ⟪Δ (Δ W) x • f x, f x⟫_ℝ := by
  set A := drift W f fun i => partialDeriv i f with hA
  have hAs : ContDiff ℝ ∞ A := contDiff_drift hW hf.smooth
  have hW1 := fun i => contDiff_partialDeriv hW i
  have hΔ := contDiff_laplacian hW
  have hf1 := fun i => hf.partialDeriv i
  have hint : ∀ {p q : EuclideanSpace ℝ ι → F}, Continuous p → IsTest q →
      Integrable fun x => ⟪p x, q x⟫_ℝ := by
    intro p q hp hq
    refine (hp.inner hq.smooth.continuous).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hq.compact.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  -- The derivative of the drift.
  have hdA : ∀ j x, ⟪partialDeriv j A x, partialDeriv j f x⟫_ℝ =
      1 * ⟪partialDeriv j f x,
        drift W (partialDeriv j f) (fun i => partialDeriv i (partialDeriv j f)) x⟫_ℝ +
      ∑ i, ⟪partialDeriv j (partialDeriv i W) x • partialDeriv i f x, partialDeriv j f x⟫_ℝ +
      1 / 2 * (partialDeriv j (Δ W) x * ⟪partialDeriv j f x, f x⟫_ℝ) := by
    intro j x
    have hd : ∀ {q : EuclideanSpace ℝ ι → F}, ContDiff ℝ ∞ q → DifferentiableAt ℝ q x :=
      fun h => h.differentiable (by simp) x
    have hd' : ∀ {q : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ q → DifferentiableAt ℝ q x :=
      fun h => h.differentiable (by simp) x
    have e1 : partialDeriv j A x = ∑ i, (partialDeriv i W x • partialDeriv i (partialDeriv j f) x +
        partialDeriv j (partialDeriv i W) x • partialDeriv i f x) +
        ((1 / 2 * Δ W x) • partialDeriv j f x + (1 / 2 * partialDeriv j (Δ W) x) • f x) := by
      have e2 := partialDeriv_add (x := x)
        (f := fun y => ∑ i, partialDeriv i W y • partialDeriv i f y)
        (g := fun y => (1 / 2 * Δ W y) • f y)
        (hd (ContDiff.sum fun i _ => (hW1 i).smul (hf1 i).smooth))
        (hd ((contDiff_const.mul hΔ).smul hf.smooth)) j
      have e3 : partialDeriv j (fun y => 1 / 2 * Δ W y) x = 1 / 2 * partialDeriv j (Δ W) x := by
        simp [partialDeriv, fderiv_const_mul (hd' hΔ)]
      have e6 := partialDeriv_sum (x := x) (s := Finset.univ)
        (f := fun i y => partialDeriv i W y • partialDeriv i f y)
        (fun i _ => hd ((hW1 i).smul (hf1 i).smooth)) j
      rw [show A = fun y => ∑ i, partialDeriv i W y • partialDeriv i f y + (1 / 2 * Δ W y) • f y
        from rfl, e2, e6,
        partialDeriv_smul (hd' (contDiff_const.mul hΔ)) (hd hf.smooth), e3]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_smul (hd' (hW1 i)) (hd (hf1 i).smooth), partialDeriv_comm hf.smooth j i]
    rw [e1, drift, Finset.sum_add_distrib]
    simp only [inner_add_right, real_inner_smul_right, inner_sum,
      real_inner_comm (partialDeriv j f x)]
    ring
  have key : ∀ j, ∫ x, ⟪A x, partialDeriv j (partialDeriv j f) x⟫_ℝ =
      -(∑ i, (∫ x, ⟪partialDeriv j (partialDeriv i W) x • partialDeriv i f x,
        partialDeriv j f x⟫_ℝ) -
        1 / 4 * ∫ x, partialDeriv j (partialDeriv j (Δ W)) x * ‖f x‖ ^ 2) := by
    intro j
    have hA' := contDiff_partialDeriv hAs j
    rw [integral_inner_partialDeriv (hAs.differentiable (by simp))
      ((hf1 j).smooth.differentiable (by simp)) j (hint hA'.continuous (hf1 j))
      (hint hAs.continuous ((hf1 j).partialDeriv j)) (hint hAs.continuous (hf1 j))]
    have h1 := HasForce.of_contDiff (hf1 j).compact (hf1 j).hasH1Gradient hW
      (contDiff_const (c := (1 : ℝ)))
    have h2 := h1.integral_eq
    have h3 := hf.hasH1Gradient.integral_partialDeriv_mul_sq_compact hf.compact
      (contDiff_partialDeriv hΔ j) j
    have i2 : ∀ i, Integrable fun x =>
        ⟪partialDeriv j (partialDeriv i W) x • partialDeriv i f x, partialDeriv j f x⟫_ℝ := fun i =>
      hint ((contDiff_partialDeriv (hW1 i) j).continuous.smul (hf1 i).smooth.continuous) (hf1 j)
    have i2s := integrable_finsetSum Finset.univ fun i _ => i2 i
    have i3 : Integrable fun x => partialDeriv j (Δ W) x * ⟪partialDeriv j f x, f x⟫_ℝ := by
      simpa only [real_inner_smul_left] using
        hint (p := fun x => partialDeriv j (Δ W) x • partialDeriv j f x)
          ((contDiff_partialDeriv hΔ j).continuous.smul (hf1 j).smooth.continuous) hf
    have i12 : Integrable fun x => 1 * ⟪partialDeriv j f x,
        drift W (partialDeriv j f) (fun i => partialDeriv i (partialDeriv j f)) x⟫_ℝ +
      ∑ i, ⟪partialDeriv j (partialDeriv i W) x • partialDeriv i f x, partialDeriv j f x⟫_ℝ :=
      h1.integrable.add i2s
    simp only [hdA]
    rw [integral_add i12 (i3.const_mul _), integral_add h1.integrable i2s,
      integral_finsetSum _ fun i _ => i2 i, integral_const_mul (1 / 2 : ℝ)]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, integral_zero, neg_zero] at h2
    linarith
  have e4 : ∀ x, ⟪Δ f x, A x⟫_ℝ = ∑ j, ⟪A x, partialDeriv j (partialDeriv j f) x⟫_ℝ := by
    intro x
    rw [laplacian_eq_sum_partialDeriv hf.smooth, sum_inner]
    exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _
  have e5 : ∫ x, ⟪Δ (Δ W) x • f x, f x⟫_ℝ =
      ∑ j, ∫ x, partialDeriv j (partialDeriv j (Δ W)) x * ‖f x‖ ^ 2 := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [real_inner_smul_left, real_inner_self_eq_norm_sq,
        laplacian_eq_sum_partialDeriv hΔ, Finset.sum_mul]
    · intro j _
      simpa only [real_inner_smul_left, real_inner_self_eq_norm_sq] using
        hint (p := fun x => partialDeriv j (partialDeriv j (Δ W)) x • f x)
          ((contDiff_partialDeriv (contDiff_partialDeriv hΔ j) j).continuous.smul
            hf.smooth.continuous) hf
  simp only [e4]
  rw [integral_finsetSum _ fun j _ => hint hAs.continuous ((hf1 j).partialDeriv j), e5]
  simp only [key, Finset.sum_neg_distrib, Finset.sum_sub_distrib, neg_neg, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [partialDeriv_comm hW]

/-- `-∫ ⟨Δf, 𝒜f⟩ = ∫ W''[∇f, ∇f] - ¼ ∫ Δ²W |f|²` for `f` in `H²` with compact support. -/
lemma HasH2Laplacian.integral_inner_drift (hc : HasCompactSupport f) (h : HasH2Laplacian f g l) :
    -∫ x, ⟪l x, drift W f g x⟫_ℝ =
      ∑ i, ∑ j, (∫ x, ⟪partialDeriv i (partialDeriv j W) x • g i x, g j x⟫_ℝ) -
        1 / 4 * ∫ x, ⟪Δ (Δ W) x • f x, f x⟫_ℝ := by
  obtain ⟨K, hK, u, hu, h0, h1, h2⟩ := h.hasH1Gradient.exists_smoothing_compact hc
  have hW2 := fun i j => (contDiff_partialDeriv (contDiff_partialDeriv hW j) i).continuous
  have t1 := ((h2 l h).integral_inner (h0.drift hK hW h1)).neg
  have t2 := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    ((h1 i).smul_continuous hK (hW2 i j)).integral_inner (h1 j)
  have t3 := ((h0.smul_continuous hK
    (contDiff_laplacian (contDiff_laplacian hW)).continuous).integral_inner h0).const_mul (1 / 4)
  refine tendsto_nhds_unique t1 ((t2.sub t3).congr fun k => ?_)
  exact (integral_inner_drift_of_isTest hW (hu k)).symm

end Commutator

end MolecularGround
