module

public import MolecularGround.Analysis.TraceBound

/-!
# Evaluation by an iterated Laplacian

In any dimension the values of a test function are bounded by its norm in `L²` and the norm of
sufficiently many Laplacians of it (`exists_evaluation_bound`). The proof uses the Fourier
transform. So a sequence of test functions that converges in `L²` together with these Laplacians
converges uniformly (`exists_uniform_limit`).
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace FourierTransform Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι]

/-- The iterated Laplacian of a smooth function. -/
def lapPower (m : ℕ) (f : EuclideanSpace ℝ ι → ℂ) : EuclideanSpace ℝ ι → ℂ :=
  match m with
  | 0 => f
  | m + 1 => lapPower m (Δ f)

lemma lapPower_succ_outer (m : ℕ) (f : EuclideanSpace ℝ ι → ℂ) :
    lapPower (m + 1) f = Δ (lapPower m f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => exact ih (Δ f)

/-- The inverse polynomial weight is square integrable if `4m` is above the dimension. -/
lemma memLp_inverse_polynomial (m : ℕ)
    (hm : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 4 * m) :
    MemLp (fun x : EuclideanSpace ℝ ι => ((1 + ‖x‖ ^ 2) ^ m)⁻¹) 2 volume := by
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (EuclideanSpace ℝ ι))) hm
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι => ((1 + ‖x‖ ^ 2) ^ m)⁻¹) volume)).2
  refine hi.congr (ae_of_all _ fun x => ?_)
  change (1 + ‖x‖ ^ 2) ^ (-(4 * (m : ℝ)) / 2) = ‖((1 + ‖x‖ ^ 2) ^ m)⁻¹‖ ^ 2
  rw [show -(4 * (m : ℝ)) / 2 = -((m * 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast, Real.norm_of_nonneg (by positivity), inv_pow,
    ← pow_mul]

/-- The iterated Laplacian of a Schwartz function. -/
lemma exists_schwartz_lapPower (m : ℕ) (f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    ∃ g : SchwartzMap (EuclideanSpace ℝ ι) ℂ, g = lapPower m f ∧
      ∀ ξ, (𝓕 g) ξ = (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) ^ m • (𝓕 f) ξ := by
  induction m with
  | zero => exact ⟨f, rfl, fun ξ => by simp⟩
  | succ m ih =>
    obtain ⟨g, h1, h2⟩ := ih
    refine ⟨Δ g, ?_, fun ξ => ?_⟩
    · rw [lapPower_succ_outer, ← h1]
      exact funext fun x => SchwartzMap.laplacian_apply g x
    · rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
        SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq, smul_apply]
      rw [show ((SchwartzMap.smulLeftCLM ℂ fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) (𝓕 g)) ξ =
        ‖ξ‖ ^ 2 • (𝓕 g) ξ from congrFun (SchwartzMap.smulLeftCLM_apply
          (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ ι)) _) ξ, h2, smul_smul, smul_smul,
        pow_succ']
      congr 1
      ring

variable [DecidableEq ι]

lemma lapPower_sub {f g : EuclideanSpace ℝ ι → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (m : ℕ) : lapPower m (f - g) = lapPower m f - lapPower m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    have h : Δ (f - g) = Δ f - Δ g := funext fun x =>
      (hf.contDiffAt.of_le (by simp)).laplacian_sub (hg.contDiffAt.of_le (by simp))
    rw [lapPower, h, ih (contDiff_laplacian hf) (contDiff_laplacian hg)]
    rfl

/-- The values are bounded by the norms in `L²` of the function and of an iterated Laplacian. -/
theorem exists_evaluation_bound (m : ℕ)
    (hm : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 4 * m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ ι → ℂ, IsTest f → ∀ x,
      ‖f x‖ ≤ C * ((eLpNorm f 2 volume).toReal + (eLpNorm (lapPower m f) 2 volume).toReal) := by
  let w : EuclideanSpace ℝ ι → ℝ := fun y => ((1 + ‖y‖ ^ 2) ^ m)⁻¹
  have hw := memLp_inverse_polynomial m hm
  refine ⟨2 ^ m * ‖hw.toLp w‖, by positivity, fun f' hf' x => ?_⟩
  let f : SchwartzMap (EuclideanSpace ℝ ι) ℂ := hf'.compact.toSchwartzMap hf'.smooth
  obtain ⟨g, hg, hgf⟩ := exists_schwartz_lapPower m f
  have hbound (g : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
      ∫ y, w y * ‖(𝓕 g) y‖ ≤ ‖hw.toLp w‖ * (eLpNorm g 2 volume).toReal := by
    have hn := ((𝓕 g).memLp 2 volume).norm
    have h1 := real_inner_le_norm (hw.toLp w) (hn.toLp _)
    rw [inner_eq_integral_of_ae hw.coeFn_toLp hn.coeFn_toLp, Lp.norm_toLp _ hn,
      eLpNorm_norm _ ((𝓕 g).memLp 2 volume).aestronglyMeasurable, ← SchwartzMap.norm_toLp,
      SchwartzMap.norm_fourier_toL2_eq, SchwartzMap.norm_toLp] at h1
    simpa only [Real.inner_apply] using h1
  have hx : ‖f x‖ ≤ ∫ y, ‖(𝓕 f) y‖ := by
    have he : f x = (𝓕⁻ (𝓕 f) : SchwartzMap (EuclideanSpace ℝ ι) ℂ) x := congrArg
      (fun g : SchwartzMap (EuclideanSpace ℝ ι) ℂ => g x)
      (FourierPair.fourierInv_fourier_eq f).symm
    rw [he, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ (-x)
  have hpoint (y : EuclideanSpace ℝ ι) :
      ‖(𝓕 f) y‖ ≤ 2 ^ m * (w y * ‖(𝓕 f) y‖ + w y * ‖(𝓕 g) y‖) := by
    rw [hgf, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg
      (show 0 ≤ 4 * Real.pi ^ 2 * ‖y‖ ^ 2 by positivity)]
    have hπ : ‖y‖ ^ 2 ≤ 4 * Real.pi ^ 2 * ‖y‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Real.pi_gt_three])
    have hP : (1 + ‖y‖ ^ 2) ^ m ≤ 2 ^ m * (1 + (4 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ m) := by
      have h1 := add_pow_le (zero_le_one' ℝ) (sq_nonneg ‖y‖) m
      rw [one_pow] at h1
      refine h1.trans (mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.sub_le m 1))
        (add_le_add_right (pow_le_pow_left₀ (sq_nonneg _) hπ m) 1) (by positivity) (by positivity))
    have h0 : 0 < (1 + ‖y‖ ^ 2) ^ m := by positivity
    calc ‖(𝓕 f) y‖ = (1 + ‖y‖ ^ 2) ^ m * (w y * ‖(𝓕 f) y‖) := (mul_inv_cancel_left₀ h0.ne' _).symm
      _ ≤ 2 ^ m * (1 + (4 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ m) * (w y * ‖(𝓕 f) y‖) :=
        mul_le_mul_of_nonneg_right hP (by positivity)
      _ = _ := by ring
  have hi (g : SchwartzMap (EuclideanSpace ℝ ι) ℂ) : Integrable fun y => w y * ‖(𝓕 g) y‖ :=
    hw.integrable_mul ((𝓕 g).memLp 2 volume).norm
  calc ‖f x‖ ≤ ∫ y, 2 ^ m * (w y * ‖(𝓕 f) y‖ + w y * ‖(𝓕 g) y‖) :=
      hx.trans (integral_mono (𝓕 f).integrable.norm (((hi f).add (hi g)).const_mul _) hpoint)
    _ = 2 ^ m * ((∫ y, w y * ‖(𝓕 f) y‖) + ∫ y, w y * ‖(𝓕 g) y‖) := by
      rw [integral_const_mul, integral_add (hi f) (hi g)]
    _ ≤ 2 ^ m * (‖hw.toLp w‖ * (eLpNorm f 2 volume).toReal +
        ‖hw.toLp w‖ * (eLpNorm g 2 volume).toReal) :=
      mul_le_mul_of_nonneg_left (add_le_add (hbound _) (hbound _)) (by positivity)
    _ = _ := by rw [hg, ← mul_add, mul_assoc]; rfl

/-- **Uniform limits.** Test functions that converge in `L²` together with an iterated Laplacian of
sufficiently high order converge uniformly. The limit satisfies the same bound. -/
theorem exists_uniform_limit (m : ℕ)
    (hm : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 4 * m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : ℕ → EuclideanSpace ℝ ι → ℂ} {u l : EuclideanSpace ℝ ι → ℂ},
      (∀ k, IsTest (v k)) → L2Limit Set.univ v u →
      L2Limit Set.univ (fun k => lapPower m (v k)) l →
      ∃ U : EuclideanSpace ℝ ι → ℂ, Continuous U ∧ U =ᵐ[volume] u ∧ TendstoUniformly v U atTop ∧
        ∀ x, ‖U x‖ ≤ C * ((eLpNorm u 2 volume).toReal + (eLpNorm l 2 volume).toReal) := by
  obtain ⟨C, hC, hbound⟩ := exists_evaluation_bound (ι := ι) m hm
  refine ⟨C, hC, fun {v u l} ht hv hl => ?_⟩
  -- the limits in `L²`
  let a := fun k => (hv.memLp k).toLp (v k)
  let b := fun k => (hl.memLp k).toLp (lapPower m (v k))
  have ha : Tendsto a atTop (𝓝 (hv.memLp_limit.toLp u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hv.memLp _ hv.memLp_limit).2 hv.tendsto
  have hb : Tendsto b atTop (𝓝 (hl.memLp_limit.toLp l)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hl.memLp _ hl.memLp_limit).2 hl.tendsto
  let V : ℕ → BoundedContinuousFunction (EuclideanSpace ℝ ι) ℂ := fun k =>
    .ofNormedAddCommGroup (v k) (ht k).smooth.continuous _ (hbound _ (ht k))
  have hd : ∀ j k, dist (V j) (V k) ≤ C * (dist (a j) (a k) + dist (b j) (b k)) := fun j k => by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
    have h1 := hbound (v j - v k) ⟨(ht j).smooth.sub (ht k).smooth,
      (ht j).compact.sub (ht k).compact⟩ x
    rw [lapPower_sub (ht j).smooth (ht k).smooth] at h1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp,
      Lp.norm_toLp]
    exact h1
  have hV : CauchySeq V := by
    have h1 := (ha.cauchySeq.prodMk hb.cauchySeq)
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h1 (ε / (2 * C + 1)) (by positivity)
    refine ⟨N, fun j hj k hk => (hd j k).trans_lt ?_⟩
    have h2 := (lt_div_iff₀ (by positivity)).1 (hN j hj k hk)
    rw [Prod.dist_eq] at h2
    have h3 := le_max_left (dist (a j) (a k)) (dist (b j) (b k))
    have h4 := le_max_right (dist (a j) (a k)) (dist (b j) (b k))
    have h5 := dist_nonneg (x := a j) (y := a k)
    simp only at h2
    nlinarith
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hV
  have hu : TendstoUniformly v U atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hU
  obtain ⟨ψ, hψ, hae⟩ := hv.exists_subseq
  refine ⟨U, U.continuous, ?_, hu, fun x => ?_⟩
  · filter_upwards [hae] with x hx
    exact tendsto_nhds_unique ((hu.tendsto_at x).comp hψ.tendsto_atTop) hx
  · have h1 := (ha.norm.add hb.norm).const_mul C
    simp only [a, b, Lp.norm_toLp] at h1
    exact le_of_tendsto_of_tendsto (hu.tendsto_at x).norm h1
      (.of_forall fun k => hbound _ (ht k) x)

end MolecularGround
