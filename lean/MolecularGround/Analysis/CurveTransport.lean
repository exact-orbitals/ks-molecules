module

public import MolecularGround.Analysis.AverageBounds
public import MolecularGround.Analysis.HolomorphicAverages
public import MolecularGround.Analysis.StretchedSolution
public import MolecularGround.Analysis.ContinuationSteps
public import MolecularGround.Analysis.CurveFamily

/-!
# The derivative in the slope

A function in `H¹` in the coordinates `x_p + s σ(x_p)` has the derivative `∑ σ(x_p) ∂_p` in `s`, if
it is tested with a fixed function (`hasDerivAt_integral_stretch`). So the derivative of a
holomorphic family `W` in `L²` that is this function for small real `s` is a multiple of the
gradient of the family, also at complex parameters (`deriv_family`). This gives the derivative of
norms with a weight that depends on the parameter (`hasDerivWithinAt_weighted`).
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C Y : ℝ} {σ : ℝ → ℝ}

/-! ## Real parameters -/

/-- The change of coordinates for a small real parameter. -/
lemma IsSlope.isStretch (h : IsSlope C Y σ) {s : ℝ} (hs : |s| * C ≤ 1 / 2) :
    IsStretch fun y => y + s * σ y := by
  have h1 : ∀ y, deriv (fun y => y + s * σ y) y = 1 + s * deriv σ y := fun y =>
    ((hasDerivAt_id y).add (((h.smooth.differentiable (by simp)) y).hasDerivAt.const_mul s)).deriv
  have h2 : ∀ y, |s * deriv σ y| ≤ 1 / 2 := fun y => by
    rw [abs_mul, abs_of_nonneg (h.deriv_nonneg y)]
    exact (mul_le_mul_of_nonneg_left (h.deriv_le y) (abs_nonneg s)).trans hs
  refine ⟨contDiff_id.add (contDiff_const.mul h.smooth), fun y => ?_, fun y => ?_⟩
  · rw [h1]
    linarith [(abs_le.1 (h2 y)).1]
  · rw [h1]
    linarith [(abs_le.1 (h2 y)).2]

omit [Fintype ι] [DecidableEq ι] in
lemma stretchAll_slope (s : ℝ) (x : EuclideanSpace ℝ ι) :
    stretchAll (fun y => y + s * σ y) x = x + s • WithLp.toLp 2 fun p => σ (x p) := by
  ext p
  simp

/-- The norm in the new coordinates. -/
lemma IsStretch.eLpNorm_comp_le {H : ℝ → ℝ} (h : IsStretch H) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : EuclideanSpace ℝ ι → F} (hf : MemLp f 2 volume) :
    eLpNorm (fun x => f (stretchAll H x)) 2 volume ≤ 2 ^ Fintype.card ι * eLpNorm f 2 volume := by
  refine ennreal_le_of_sq_le ?_
  have h1 : ∫ x, ‖f (stretchAll H x)‖ ^ 2 ≤ 2 ^ Fintype.card ι * ∫ x, ‖f x‖ ^ 2 := by
    rw [← h.integral_stretchAll fun x => ‖f x‖ ^ 2, ← integral_const_mul]
    have h2 : Continuous fun x : EuclideanSpace ℝ ι => ∏ q, deriv H (x q) :=
      (contDiff_coordinate_prod (contDiff_infty_iff_deriv.1 h.smooth).2 _).continuous
    have h3 := ((h.memLp_comp hf).integrable_norm_pow two_ne_zero).bdd_mul
      (c := 2 ^ Fintype.card ι) h2.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun q _ => (h.pos _).le), Fintype.card,
          ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun q _ => (h.pos _).le) fun q _ => h.le_two _)
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (h3.const_mul _)
      (ae_of_all _ fun x => ?_)
    dsimp only
    rw [smul_eq_mul, ← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [Fintype.card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod₀ fun p _ => by linarith [h.half_le (x p)]
  rw [mul_pow, eLpNorm_two_sq_eq_ofReal (h.memLp_comp hf), eLpNorm_two_sq_eq_ofReal hf]
  have h4 : ((2 : ℝ≥0∞) ^ Fintype.card ι) ^ 2 = ENNReal.ofReal ((2 ^ Fintype.card ι) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  rw [h4, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun x => sq_nonneg _)))
  exact le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero

/-- The derivative for a smooth function. -/
lemma hasDerivAt_integral_smooth (h : ContDiff ℝ ∞ σ) {u : EuclideanSpace ℝ ι → ℂ}
    (hu : ContDiff ℝ ∞ u) {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, a x • u (stretchAll (fun y => y + s * σ y) x))
      (∑ p, ∫ x, (a x * σ (x p)) • partialDeriv p u (stretchAll (fun y => y + s₀ * σ y) x)) s₀ := by
  let v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 fun p => σ (x p)
  have hv : Continuous v := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p => h.continuous.comp (PiLp.continuous_apply 2 _ p))
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  let F' : ℝ → EuclideanSpace ℝ ι → ℂ := fun s x => a x • fderiv ℝ u (x + s • v x) (v x)
  have hF' : Continuous (Function.uncurry F') := by
    refine (ha.smooth.continuous.comp continuous_snd).smul ?_
    exact (hfd.comp (continuous_snd.add (continuous_fst.smul (hv.comp continuous_snd)))).clm_apply
      (hv.comp continuous_snd)
  have hF0 : ∀ s, ∀ x ∉ tsupport a, F' s x = 0 := fun s x hx => by
    simp only [F', image_eq_zero_of_notMem_tsupport hx, zero_smul]
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod
    ha.compact).exists_bound_of_continuousOn hF'.continuousOn
  have hc : ∀ s : ℝ, Continuous fun x => a x • u (x + s • v x) := fun s =>
    ha.smooth.continuous.smul (hu.continuous.comp (continuous_id.add (hv.const_smul s)))
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ)
    (F := fun s x => a x • u (x + s • v x)) (F' := F') (x₀ := s₀) (s := Icc (s₀ - 1) (s₀ + 1))
    (bound := (tsupport a).indicator fun _ => M) (Icc_mem_nhds (by linarith) (by linarith))
    (.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc s₀).integrable_of_hasCompactSupport ha.compact.smul_right)
    (hF'.comp (Continuous.prodMk_right s₀)).aestronglyMeasurable
    (ae_of_all _ fun x s hs => ?_)
    ((integrable_indicator_iff ha.compact.measurableSet).2
      (integrableOn_const ha.compact.measure_lt_top.ne))
    (ae_of_all _ fun x s _ => ?_)
  · have h2 := h1.2
    simp only [v, ← stretchAll_slope] at h2
    refine h2.congr_deriv ?_
    rw [← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [F', v, ← stretchAll_slope, fderiv_apply_eq_sum, Finset.smul_sum, smul_smul]
    · intro p _
      refine Continuous.integrable_of_hasCompactSupport ?_ (ha.compact.mul_right.smul_right)
      refine (ha.smooth.continuous.mul (h.continuous.comp (PiLp.continuous_apply 2 _ p))).smul ?_
      simp only [stretchAll_slope]
      exact (contDiff_partialDeriv hu p).continuous.comp (continuous_id.add (hv.const_smul s₀))
  · by_cases hx : x ∈ tsupport a
    · rw [indicator_of_mem hx]
      exact hM (s, x) ⟨hs, hx⟩
    · rw [hF0 s x hx, norm_zero, indicator_of_notMem hx]
  · have h3 : HasDerivAt (fun s : ℝ => x + s • v x) (v x) s := by
      simpa using ((hasDerivAt_id s).smul_const (v x)).const_add x
    exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h3).const_smul (a x)

omit [Fintype ι] in
lemma tendstoUniformlyOn_sum {X : Type*} {u : ι → ℕ → X → ℂ} {f : ι → X → ℂ} {S : Set X}
    (s : Finset ι) (h : ∀ p, TendstoUniformlyOn (u p) (f p) atTop S) :
    TendstoUniformlyOn (fun k x => ∑ p ∈ s, u p k x) (fun x => ∑ p ∈ s, f p x) atTop S := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun v hv => .of_forall fun _ _ _ => refl_mem_uniformity hv
  | insert p s hp ih =>
    simp only [Finset.sum_insert hp]
    exact (h p).add ih

/-- Averages in the new coordinates converge uniformly for small parameters. -/
lemma tendstoUniformlyOn_integral_stretch (h : IsSlope C Y σ) {u : ℕ → EuclideanSpace ℝ ι → ℂ}
    {f : EuclideanSpace ℝ ι → ℂ} (hu : L2Limit univ u f) {a : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp a 2 volume) : TendstoUniformlyOn
      (fun k (s : ℝ) => ∫ x, a x • u k (stretchAll (fun y => y + s * σ y) x))
      (fun s => ∫ x, a x • f (stretchAll (fun y => y + s * σ y) x)) atTop
        {s : ℝ | |s| * C < 1 / 2} := by
  have ha' : MemLp (fun x => (a x : ℂ)) 2 volume := ha.ofReal
  set A := (eLpNorm (fun x => (a x : ℂ)) 2 volume).toReal
  have h1 : Tendsto (fun k => A * (2 ^ Fintype.card ι * eLpNorm (u k - f) 2 volume).toReal) atTop
      (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := 2 ^ Fintype.card ι) hu.tendsto
      (.inr (by finiteness))
    rw [mul_zero] at h2
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).const_mul A
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(h1.eventually (gt_mem_nhds hε))] with k hk s hs
  have hH := h.isStretch (le_of_lt hs)
  have hd : MemLp (u k - f) 2 volume := (hu.memLp k).sub hu.memLp_limit
  rw [dist_comm, dist_eq_norm,
    ← integral_sub (L2Limit.integrable_smul ha (hH.memLp_comp (hu.memLp k)))
    (L2Limit.integrable_smul ha (hH.memLp_comp hu.memLp_limit))]
  refine lt_of_le_of_lt ?_ hk
  have h3 := norm_integral_mul_le ha' (hH.memLp_comp hd)
  simp only [Pi.sub_apply, ← Complex.real_smul, smul_sub] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ (hH.eLpNorm_comp_le hd))
    ENNReal.toReal_nonneg)
  exact ENNReal.mul_ne_top (by finiteness) hd.eLpNorm_ne_top

/-- **The derivative for a function in `H¹`.** -/
theorem hasDerivAt_integral_stretch (h : IsSlope C Y σ) {Ψ : EuclideanSpace ℝ ι → ℂ}
    {g : ι → EuclideanSpace ℝ ι → ℂ} (hΨ : HasH1Gradient Ψ g) {a : EuclideanSpace ℝ ι → ℝ}
    (ha : IsTest a) {s₀ : ℝ} (hs₀ : |s₀| * C < 1 / 2) :
      HasDerivAt (fun s : ℝ => ∫ x, a x • Ψ (stretchAll (fun y => y + s * σ y) x))
        (∫ x, a x • ∑ p, σ (x p) • g p (stretchAll (fun y => y + s₀ * σ y) x)) s₀ := by
  obtain ⟨u, hus, hu, hug, -⟩ := hΨ.exists_smoothing
  have hopen : IsOpen {s : ℝ | |s| * C < 1 / 2} :=
    isOpen_lt (continuous_abs.mul continuous_const) continuous_const
  have hu' : L2Limit univ u Ψ := ⟨hu.memLp, hu.memLp_limit, hu.tendsto, by simp, by simp⟩
  have hug' : ∀ p, L2Limit univ (fun k => partialDeriv p (u k)) (g p) := fun p =>
    ⟨(hug p).memLp, (hug p).memLp_limit, (hug p).tendsto, by simp, by simp⟩
  have hap : ∀ p, MemLp (fun x => a x * σ (x p)) 2 volume := fun p => by
    refine Continuous.memLp_of_hasCompactSupport ?_ ha.compact.mul_right
    exact ha.smooth.continuous.mul (h.smooth.continuous.comp (PiLp.continuous_apply 2 _ p))
  have h1 : TendstoUniformlyOn (fun k (s : ℝ) => ∑ p, ∫ x, (a x * σ (x p)) •
      partialDeriv p (u k) (stretchAll (fun y => y + s * σ y) x))
        (fun s => ∑ p, ∫ x, (a x * σ (x p)) • g p (stretchAll (fun y => y + s * σ y) x)) atTop
          {s : ℝ | |s| * C < 1 / 2} :=
    tendstoUniformlyOn_sum _ fun p => tendstoUniformlyOn_integral_stretch h (hug' p) (hap p)
  have h2 := hasDerivAt_of_tendstoUniformlyOn hopen h1
    (Eventually.of_forall fun k s _ => hasDerivAt_integral_smooth h.smooth (hus k) ha s)
    (fun s hs => (tendstoUniformlyOn_integral_stretch h hu' ha.memLp).tendsto_at hs) hs₀
  refine h2.congr_deriv ?_
  have hH := h.isStretch (le_of_lt hs₀)
  rw [← integral_finsetSum _ fun p _ =>
    L2Limit.integrable_smul (hap p) (hH.memLp_comp (hug' p).memLp_limit)]
  simp only [Finset.smul_sum, smul_smul]

/-! ## Complex parameters -/

/-- The product of a bounded function and a function in `L²`. -/
def boundedProduct : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2

omit [DecidableEq ι] in
lemma boundedProduct_ae (f : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ ι)))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    boundedProduct f u =ᵐ[volume] fun x => f x * u x :=
  ContinuousLinearMap.coeFn_holder _ f u

omit [DecidableEq ι] in
lemma inner_real_eq_integral {a : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => (a x : ℂ)) 2 volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ⟪ha.toLp (fun x => (a x : ℂ)), u⟫_ℂ = ∫ x, a x • u x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

/-- **The derivative of a holomorphic family.** For small real `s` the function `W s` is `Ψ` in the
coordinates `x_p + s σ(x_p)`, and `Γ p s` are its derivatives. Then the derivative of `W` in the
parameter is a multiple of `Γ` everywhere. -/
theorem deriv_family (h : IsSlope C Y σ) {Ψ : EuclideanSpace ℝ ι → ℂ}
    {g : ι → EuclideanSpace ℝ ι → ℂ} (hΨ : HasH1Gradient Ψ g) {ρ T : ℝ} (hρ : 0 < ρ)
    (hρC : ρ * C ≤ 1 / 8) (hT : 0 ≤ T) {W : ℂ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))}
    {Γ : ι → ℂ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hW : DifferentiableOn ℂ W (stadium ρ (-Complex.I) T))
    (hΓ : ∀ p, DifferentiableOn ℂ (Γ p) (stadium ρ (-Complex.I) T))
    (hW0 : ∀ᶠ s : ℝ in 𝓝 0, W s =ᵐ[volume] fun x => Ψ (stretchAll (fun y => y + s * σ y) x))
    (hΓ0 : ∀ p, ∀ᶠ s : ℝ in 𝓝 0, Γ p s =ᵐ[volume] fun x =>
      (1 + s * deriv σ (x p)) • g p (stretchAll (fun y => y + s * σ y) x)) :
    ∀ z ∈ stadium ρ (-Complex.I) T, deriv W z =ᵐ[volume] fun x =>
      ∑ p, σ (x p) / (1 + z * deriv σ (x p)) * Γ p z x := by
  set O := stadium ρ (-Complex.I) T with hO
  have hOo : IsOpen O := isOpen_stadium
  have hO0 : (0 : ℂ) ∈ O := mem_stadium le_rfl hT (by simpa using hρ)
  have hσc := h.smooth.continuous
  have hσd : Continuous (deriv σ) := (contDiff_infty_iff_deriv.1 h.smooth).2.continuous
  obtain ⟨N, hN⟩ := h.bounded
  -- the factors
  have hre : ∀ z ∈ O, ∀ y : ℝ, 7 / 8 ≤ (1 + z * deriv σ y).re := fun z hz y => by
    obtain ⟨s, hs, hsT, hzs⟩ := exists_of_mem_stadium hT hz
    have h1 : |z.re| ≤ ρ := by
      have h2 := Complex.abs_re_le_norm (z - s • -Complex.I)
      simp only [Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.neg_re,
        Complex.I_re, neg_zero, mul_zero, sub_zero] at h2
      exact h2.trans hzs.le
    have h3 : |z.re * deriv σ y| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg (h.deriv_nonneg y)]
      exact (mul_le_mul h1 (h.deriv_le y) (h.deriv_nonneg y) hρ.le).trans hρC
    simp only [Complex.add_re, Complex.one_re, Complex.re_mul_ofReal]
    linarith [(abs_le.1 h3).1]
  have hnorm : ∀ z ∈ O, ∀ y : ℝ, 7 / 8 ≤ ‖1 + z * deriv σ y‖ := fun z hz y =>
    (hre z hz y).trans (Complex.re_le_norm _)
  let m : ι → ℂ → EuclideanSpace ℝ ι → ℂ := fun p z x => σ (x p) / (1 + z * deriv σ (x p))
  have hx : ∀ p, Continuous fun x : EuclideanSpace ℝ ι => x p := PiLp.continuous_apply 2 _
  have hmc : ∀ p, ∀ z ∈ O, Continuous (m p z) := fun p z hz =>
    (Complex.continuous_ofReal.comp (hσc.comp (hx p))).div (continuous_const.add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hσd.comp (hx p))))) fun x h0 => by
        have := hnorm z hz (x p)
        rw [h0, norm_zero] at this
        norm_num at this
  have hmb : ∀ p, ∀ z ∈ O, ∀ x, ‖m p z x‖ ≤ N * (8 / 7) := fun p z hz x => by
    have h1 := hnorm z hz (x p)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    refine mul_le_mul (hN _) ?_ (by positivity) ((abs_nonneg _).trans (hN 0))
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hmd : ∀ p x, DifferentiableOn ℂ (fun z => m p z x) O := fun p x z hz => by
    have h1 : 1 + z * ((deriv σ (x p) : ℝ) : ℂ) ≠ 0 := fun h0 => by
      have := hnorm z hz (x p)
      rw [h0, norm_zero] at this
      norm_num at this
    have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 + z * ((deriv σ (x p) : ℝ) : ℂ)) z := by fun_prop
    exact (DifferentiableAt.fun_div (differentiableAt_const _) h2 h1).differentiableWithinAt
  have hM := fun p => (differentiableOn_multiplier (μ := volume) hOo
    (fun z hz => (hmc p z hz).aestronglyMeasurable) (hmd p) (hmb p)).1
  have hMae : ∀ p, ∀ z ∈ O, multiplier volume (m p z) =ᵐ[volume] m p z := fun p z hz =>
    multiplier_ae (memLp_top_of_bound (hmc p z hz).aestronglyMeasurable _
      (ae_of_all _ (hmb p z hz)))
  -- both sides are holomorphic
  have hright : DifferentiableOn ℂ
      (fun z => ∑ p, boundedProduct (multiplier volume (m p z)) (Γ p z)) O := by
    refine DifferentiableOn.fun_sum fun p _ => ?_
    exact (boundedProduct.differentiable.comp_differentiableOn (hM p)).clm_apply (hΓ p)
  have hsum : ∀ z ∈ O, ∑ p, boundedProduct (multiplier volume (m p z)) (Γ p z) =ᵐ[volume]
      fun x => ∑ p, m p z x * Γ p z x := fun z hz => by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [eventually_all.2 fun p => hMae p z hz, eventually_all.2 fun p =>
      boundedProduct_ae (multiplier volume (m p z)) (Γ p z)] with x h1 h2
    exact Finset.sum_congr rfl fun p _ => by rw [h2 p, h1 p]
  have heq : EqOn (deriv W)
      (fun z => ∑ p, boundedProduct (multiplier volume (m p z)) (Γ p z)) O := by
    refine eqOn_of_eventually_real hOo convex_stadium hO0 (hW.deriv hOo) hright ?_
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, (s : ℂ) ∈ O := by
      have := Complex.continuous_ofReal.continuousAt (x := 0)
      exact this.eventually_mem (hOo.mem_nhds (by simpa using hO0))
    have h2 : ∀ᶠ s : ℝ in 𝓝 0, |s| * C < 1 / 2 :=
      (isOpen_lt (continuous_abs.mul continuous_const) continuous_const).mem_nhds (by simp)
    filter_upwards [h1, h2, hW0.eventually_nhds, eventually_all.2 hΓ0] with s hs hsC hWs hΓs
    have hH := h.isStretch hsC.le
    refine Lp.ext (EventuallyEq.trans ?_ (hsum s hs).symm)
    have h3 : (fun x => ∑ p, m p s x * Γ p s x) =ᵐ[volume] fun x =>
        ∑ p, σ (x p) • g p (stretchAll (fun y => y + s * σ y) x) := by
      filter_upwards [eventually_all.2 hΓs] with x hx
      refine Finset.sum_congr rfl fun p _ => ?_
      have h4 : (1 + s * ((deriv σ (x p) : ℝ) : ℂ)) ≠ 0 := fun h0 => by
        have := hnorm s hs (x p)
        rw [h0, norm_zero] at this
        norm_num at this
      rw [hx p]
      simp only [m, Complex.real_smul]
      push_cast
      field_simp
    refine EventuallyEq.trans ?_ h3.symm
    have h5 : MemLp (fun x => ∑ p, σ (x p) • g p (stretchAll (fun y => y + s * σ y) x)) 2
        volume := ((memLp_congr_ae ((hsum s hs).trans h3)).1 (Lp.memLp _))
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
      (h5.locallyIntegrable one_le_two) fun a ha hac => ?_
    have hat : IsTest a := ⟨ha, hac⟩
    have h6 : HasDerivAt (fun s : ℝ => W s) (deriv W s) s := 
      ((hW.differentiableAt (hOo.mem_nhds hs)).hasDerivAt.scomp s
        Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
    have h7 := ((innerSL ℂ (hat.memLp.ofReal.toLp (fun x => (a x : ℂ)))).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt s h6
    simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
      inner_real_eq_integral] at h7
    refine h7.unique ((hasDerivAt_integral_stretch h hΨ hat hsC).congr_of_eventuallyEq ?_)
    filter_upwards [hWs] with t ht
    exact integral_congr_ae (by filter_upwards [ht] with x hx; rw [hx])
  intro z hz
  rw [heq hz]
  exact hsum z hz

/-! ## Weighted norms -/

omit [DecidableEq ι] in
lemma norm_sq_eq_integral (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)

omit [DecidableEq ι] in
/-- The quotient of the weights `e^{z m}` and `e^{r R}` is a holomorphic function of `z`, for
`Re z < r`. -/
lemma exists_weight_quotient {m : EuclideanSpace ℝ ι → ℝ} (hm : Continuous m)
    (hmb : ∀ x, 0 ≤ m x ∧ m x ≤ 1 + ‖x‖) {r : ℝ} (hr : 0 ≤ r) :
    ∃ F : ℂ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ ι)),
      DifferentiableOn ℂ F {z : ℂ | z.re < r} ∧ ∀ a : ℝ, a < r →
        (F a =ᵐ[volume] fun x => (Real.exp (a * m x - r * roundLength x) : ℂ)) ∧
          deriv F a =ᵐ[volume] fun x => (m x * Real.exp (a * m x - r * roundLength x) : ℂ) := by
  let B : ℂ → EuclideanSpace ℝ ι → ℂ := fun z x => Complex.exp (z * m x - (r * roundLength x : ℝ))
  have hP : IsOpen {z : ℂ | z.re < r} := isOpen_lt Complex.continuous_re continuous_const
  have hBc : ∀ z, Continuous (B z) := fun z => Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp hm)).sub
      (Complex.continuous_ofReal.comp (continuous_const.mul contDiff_roundLength.continuous)))
  have hBd : ∀ x z, HasDerivAt (fun z => B z x) (m x * B z x) z := fun x z => by
    have h1 := (((hasDerivAt_id z).mul_const (m x : ℂ)).sub_const
      ((r * roundLength x : ℝ) : ℂ)).cexp
    simpa [B, mul_comm] using h1
  have hBb : ∀ z ∈ {z : ℂ | z.re < r}, ∀ x, ‖B z x‖ ≤ Real.exp r := fun z hz x => by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.sub_re, Complex.re_mul_ofReal,
      Complex.ofReal_re]
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hz) (hmb x).1
    have h2 := mul_le_mul_of_nonneg_left (hmb x).2 hr
    have h3 := mul_le_mul_of_nonneg_left (norm_le_roundLength x) hr
    linarith
  obtain ⟨hF, hF'⟩ := differentiableOn_multiplier (μ := volume) hP
    (fun z _ => (hBc z).aestronglyMeasurable)
    (fun x z _ => (hBd x z).differentiableAt.differentiableWithinAt) hBb
  have hBr : ∀ (a : ℝ) x, B a x = Real.exp (a * m x - r * roundLength x) := fun a x => by
    simp only [B, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_mul]
  refine ⟨_, hF, fun a ha => ⟨?_, ?_⟩⟩
  · filter_upwards [multiplier_ae (memLp_top_of_bound (hBc a).aestronglyMeasurable _
      (ae_of_all volume (hBb a (by simpa using ha))))] with x hx
    rw [hx, hBr]
  · filter_upwards [hF' a (by simpa using ha)] with x hx
    rw [hx, (hBd x a).deriv, hBr]

omit [DecidableEq ι] in
/-- The function `e^{c m} U` on the segment from `0` to `-iT`, as a differentiable function with
values in `L²`. -/
lemma exists_weighted_curve {O : Set ℂ} (hO : IsOpen O) {T r : ℝ}
    (hT : ∀ t ∈ Icc 0 T, -((t : ℂ) * Complex.I) ∈ O) {U V : ℂ → EuclideanSpace ℝ ι → ℂ}
    {W : ℂ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))} (hW : DifferentiableOn ℂ W O)
    (hWe : ∀ z ∈ O, W z =ᵐ[volume] fun x => Real.exp (r * roundLength x) • U z x)
    (hWe' : ∀ z ∈ O, deriv W z =ᵐ[volume] fun x => Real.exp (r * roundLength x) • V z x)
    {m : EuclideanSpace ℝ ι → ℝ} (hm : Continuous m) (hmb : ∀ x, 0 ≤ m x ∧ m x ≤ 1 + ‖x‖)
    (hr : 0 ≤ r) {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivWithinAt c c' (Icc 0 T) t) (hcr : c t < r)
    (ht : t ∈ Icc 0 T) : ∃ (y : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))
      (y' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))), HasDerivWithinAt y y' (Icc 0 T) t ∧
        (∀ s ∈ Icc 0 T, c s < r →
          y s =ᵐ[volume] fun x => Real.exp (c s * m x) * U (-(s * Complex.I)) x) ∧
        y' =ᵐ[volume] fun x => Real.exp (c t * m x) *
          (c' * m x * U (-(t * Complex.I)) x + -Complex.I * V (-(t * Complex.I)) x) := by
  obtain ⟨F, hF, hFe⟩ := exists_weight_quotient hm hmb hr
  have hP : IsOpen {z : ℂ | z.re < r} := isOpen_lt Complex.continuous_re continuous_const
  have hweight : ∀ a x, (Real.exp (a * m x - r * roundLength x) : ℂ) *
      Real.exp (r * roundLength x) = Real.exp (a * m x) := fun a x => by
    rw [← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
  have h1 : HasDerivWithinAt (fun s : ℝ => F (c s)) ((c' : ℂ) • deriv F (c t)) (Icc 0 T) t :=
    HasDerivAt.scomp_hasDerivWithinAt t
      (hF.differentiableAt (hP.mem_nhds (by simpa using hcr))).hasDerivAt hc.ofReal_comp
  have h2 : HasDerivWithinAt (fun s : ℝ => W (-(s * Complex.I)))
      (-Complex.I • deriv W (-(t * Complex.I))) (Icc 0 T) t := by
    refine HasDerivAt.scomp_hasDerivWithinAt t
      (hW.differentiableAt (hO.mem_nhds (hT t ht))).hasDerivAt ?_
    exact (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).neg.congr_deriv
      (by simp)).hasDerivWithinAt
  refine ⟨_, _, (boundedProduct.bilinearRestrictScalars ℝ).hasDerivWithinAt_of_bilinear h1 h2,
    fun s hs hsr => ?_, ?_⟩
  · filter_upwards [boundedProduct_ae (F (c s)) (W (-(s * Complex.I))),
      (hFe (c s) hsr).1, hWe _ (hT s hs)] with x h1 h2 h3
    refine h1.trans ?_
    rw [h2, h3, Complex.real_smul, ← mul_assoc, hweight]
  · filter_upwards [Lp.coeFn_add
        (boundedProduct (F (c t)) (-Complex.I • deriv W (-(t * Complex.I))))
        (boundedProduct ((c' : ℂ) • deriv F (c t)) (W (-(t * Complex.I)))),
      boundedProduct_ae (F (c t)) (-Complex.I • deriv W (-(t * Complex.I))),
      boundedProduct_ae ((c' : ℂ) • deriv F (c t)) (W (-(t * Complex.I))),
      Lp.coeFn_smul (-Complex.I) (deriv W (-(t * Complex.I))),
      Lp.coeFn_smul (c' : ℂ) (deriv F (c t)), (hFe (c t) hcr).1, (hFe (c t) hcr).2,
      hWe _ (hT t ht), hWe' _ (hT t ht)] with x e1 e2 e3 e4 e5 e6 e7 e8 e9
    refine e1.trans ?_
    rw [Pi.add_apply, e2, e3, e4, e5, Pi.smul_apply, Pi.smul_apply, e6, e7, e8, e9, ← hweight]
    simp only [Complex.real_smul, smul_eq_mul]
    ring

omit [DecidableEq ι] in
/-- **The derivative of a weighted norm.** If `e^{r R} U` is a holomorphic function with values in
`L²` for every `r < D`, with the derivative `e^{r R} V`, then the squared norm of `e^{c m} U` on the
segment from `0` to `-iT` has the derivative that the product rule gives, for weights `m` with
`0 ≤ m ≤ 1 + |x|` and `c < D`. -/
theorem hasDerivWithinAt_weighted {O : Set ℂ} (hO : IsOpen O) {D T : ℝ}
    (hT : ∀ t ∈ Icc 0 T, -((t : ℂ) * Complex.I) ∈ O) {U V : ℂ → EuclideanSpace ℝ ι → ℂ}
    (h : ∀ r, 0 ≤ r → r < D → ∃ W : ℂ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
      DifferentiableOn ℂ W O ∧
        (∀ z ∈ O, W z =ᵐ[volume] fun x => Real.exp (r * roundLength x) • U z x) ∧
          ∀ z ∈ O, deriv W z =ᵐ[volume] fun x => Real.exp (r * roundLength x) • V z x)
    {m : EuclideanSpace ℝ ι → ℝ} (hm : Continuous m) (hmb : ∀ x, 0 ≤ m x ∧ m x ≤ 1 + ‖x‖)
    {c c' : ℝ → ℝ} (hc : ∀ t ∈ Icc 0 T, 0 ≤ c t ∧ c t < D ∧
      HasDerivWithinAt c (c' t) (Icc 0 T) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s : ℝ => ∫ x, Real.exp (2 * c s * m x) * ‖U (-(s * Complex.I)) x‖ ^ 2)
      (2 * ∫ x, Real.exp (2 * c t * m x) * (c' t * m x * ‖U (-(t * Complex.I)) x‖ ^ 2 +
        (star (U (-(t * Complex.I)) x) * (-Complex.I * V (-(t * Complex.I)) x)).re))
      (Icc 0 T) t := by
  obtain ⟨hc0, hcD, hcd⟩ := hc t ht
  obtain ⟨r, hcr, hrD⟩ := exists_between hcD
  have hr0 : 0 ≤ r := hc0.trans hcr.le
  obtain ⟨W, hW, hWe, hWe'⟩ := h r hr0 hrD
  obtain ⟨y, y', h1, hy, hy'⟩ := exists_weighted_curve hO hT hW hWe hWe' hm hmb hr0 hcd hcr ht
  have hsq : ∀ a x, Real.exp (2 * a * m x) = Real.exp (a * m x) ^ 2 := fun a x => by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hnorm : ∀ s ∈ Icc 0 T, c s < r →
      ‖y s‖ ^ 2 = ∫ x, Real.exp (2 * c s * m x) * ‖U (-(s * Complex.I)) x‖ ^ 2 :=
    fun s hs hsr => by
      rw [norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hy s hs hsr] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow, hsq]
  have hinner : ⟪y t, y'⟫_ℝ = ∫ x, Real.exp (2 * c t * m x) *
      (c' t * m x * ‖U (-(t * Complex.I)) x‖ ^ 2 +
        (star (U (-(t * Complex.I)) x) * (-Complex.I * V (-(t * Complex.I)) x)).re) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hy t ht hcr, hy'] with x e1 e2
    rw [e1, e2, hsq, Complex.inner]
    generalize U (-(t * Complex.I)) x = u, V (-(t * Complex.I)) x = v, Real.exp (c t * m x) = e
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, map_mul,
      Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  rw [← hinner]
  refine h1.norm_sq.congr_of_eventuallyEq ?_ (hnorm t ht hcr).symm
  filter_upwards [self_mem_nhdsWithin, hcd.continuousWithinAt.eventually_mem
    (Iio_mem_nhds hcr)] with s hs hsr
  exact (hnorm s hs hsr).symm

end MolecularGround
