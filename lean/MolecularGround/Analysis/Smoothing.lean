module

public import MolecularGround.Analysis.L2Limit
public import MolecularGround.Analysis.PartialDeriv

/-!
# Approximation by smooth functions

Convolution with a narrow bump approximates a function in `H¹` by smooth functions. The functions,
their partial derivatives and, in `H²`, their Laplacians converge in `L²`, and their supports stay
near the support of the limit (`HasH1Gradient.exists_smoothing`).
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Laplacian InnerProductSpace ENNReal Convolution

public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ## Convolution with a bump in `L²` -/

section Bump

variable [CompleteSpace F] {g : EuclideanSpace ℝ ι → F} (hg : MemLp g 2 volume)
  (b : ContDiffBump (0 : EuclideanSpace ℝ ι))

/-- Averages respect bounds. -/
lemma convolution_mem_closedBall (hg : AEStronglyMeasurable g volume) {z : F} {C : ℝ}
    (hC : ∀ᵐ x, g x ∈ Metric.closedBall z C) (x : EuclideanSpace ℝ ι) :
    (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) x ∈ Metric.closedBall z C := by
  classical
  obtain ⟨y, hy⟩ := hC.exists
  have h1 : g =ᵐ[volume] fun x => if g x ∈ Metric.closedBall z C then g x else z := by
    filter_upwards [hC] with x hx
    rw [ite_eq_left hx]
  rw [convolution_congr _ .rfl h1]
  refine dist_convolution_le (dist_nonneg.trans hy) b.support_normed_eq.subset b.nonneg_normed
    b.integral_normed (hg.congr h1) fun x _ => ?_
  split_ifs with h2
  · exact h2
  · simpa using dist_nonneg.trans hy

include hg

/-- Jensen's inequality for the square of an average. -/
private lemma norm_convolution_sq_le (x : EuclideanSpace ℝ ι) :
    ‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] g) x‖ ^ 2 ≤
      (b.normed volume ⋆[lsmul ℝ ℝ, volume] fun y => ‖g y‖ ^ 2) x := by
  set c : F := (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) x with hc
  set w : EuclideanSpace ℝ ι → ℝ := fun y => b.normed volume (x - y) with hw
  have hwi : Integrable w := b.integrable_normed.comp_sub_left x
  have hw1 : ∫ y, w y = 1 := by
    rw [hw, integral_sub_left_eq_self, b.integral_normed]
  have hi : Integrable fun y => w y • g y :=
    b.hasCompactSupport_normed.convolutionExists_right (lsmul ℝ ℝ).flip
      (hg.locallyIntegrable (by norm_num)) b.continuous_normed x
  have his : Integrable fun y => w y * ‖g y‖ ^ 2 :=
    b.hasCompactSupport_normed.convolutionExists_right (lsmul ℝ ℝ).flip
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg).locallyIntegrable
      b.continuous_normed x
  have hcw : ∫ y, w y • g y = c := by
    rw [hc, convolution_eq_swap]
    rfl
  have h1 : ∫ y, ⟪c, w y • g y⟫_ℝ = ‖c‖ ^ 2 := by
    rw [integral_inner hi c, hcw, real_inner_self_eq_norm_sq]
  have h2 : 0 ≤ ∫ y, (w y * ‖g y‖ ^ 2 - 2 * ⟪c, w y • g y⟫_ℝ + w y * ‖c‖ ^ 2) := by
    refine integral_nonneg fun y => ?_
    have h3 : w y * ‖g y‖ ^ 2 - 2 * ⟪c, w y • g y⟫_ℝ + w y * ‖c‖ ^ 2 = w y * ‖g y - c‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]
      ring
    simp only [h3]
    exact mul_nonneg (b.nonneg_normed _) (sq_nonneg _)
  have hi2 : Integrable fun y => 2 * ⟪c, w y • g y⟫_ℝ := (hi.const_inner c).const_mul 2
  have hsub : Integrable fun y => w y * ‖g y‖ ^ 2 - 2 * ⟪c, w y • g y⟫_ℝ := his.sub hi2
  rw [integral_add hsub (hwi.mul_const _), integral_sub his hi2, integral_const_mul,
    integral_mul_const, h1, hw1] at h2
  rw [convolution_eq_swap]
  change ‖c‖ ^ 2 ≤ ∫ y, w y * ‖g y‖ ^ 2
  linarith

lemma memLp_convolution_and_eLpNorm_le :
    MemLp (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) 2 volume ∧
      eLpNorm (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) 2 volume ≤ eLpNorm g 2 volume := by
  have hs := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hm : Continuous (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) :=
    b.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      b.continuous_normed (hg.locallyIntegrable (by norm_num))
  have he : Integrable (b.normed volume ⋆[lsmul ℝ ℝ, volume] fun y => ‖g y‖ ^ 2) :=
    b.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hs
  have hi : Integrable fun x => ‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] g) x‖ ^ 2 := by
    refine he.mono' (hm.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using norm_convolution_sq_le hg b x
  have hL := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hi
  refine ⟨hL, ?_⟩
  refine (ENNReal.toReal_le_toReal hL.eLpNorm_ne_top hg.eLpNorm_ne_top).1 ?_
  refine (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 ?_
  rw [toReal_eLpNorm_sq hL, toReal_eLpNorm_sq hg]
  calc
    _ ≤ ∫ x, (b.normed volume ⋆[lsmul ℝ ℝ, volume] fun y => ‖g y‖ ^ 2) x :=
      integral_mono hi he (norm_convolution_sq_le hg b)
    _ = ∫ x, ‖g x‖ ^ 2 := by
      rw [integral_convolution (lsmul ℝ ℝ) b.integrable_normed hs, b.integral_normed]
      simp

omit b in
/-- Convolutions with bumps of shrinking radius converge in `L²`. By Fatou's lemma the norms of
`u k + g` tend to `2 ‖g‖`, and the parallelogram identity gives convergence. -/
lemma tendsto_convolution {b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ ι)}
    (hr : Tendsto (fun k => (b k).rOut) atTop (𝓝 0))
    (hbr : ∀ᶠ k in atTop, (b k).rOut ≤ 2 * (b k).rIn) :
    Tendsto (fun k => eLpNorm ((b k).normed volume ⋆[lsmul ℝ ℝ, volume] g - g) 2 volume)
      atTop (𝓝 0) := by
  set u := fun k => (b k).normed volume ⋆[lsmul ℝ ℝ, volume] g with hu
  have hm : ∀ k, MemLp (u k) 2 volume := fun k => (memLp_convolution_and_eLpNorm_le hg (b k)).1
  have hb : ∀ k, eLpNorm (u k) 2 volume ≤ eLpNorm g 2 volume :=
    fun k => (memLp_convolution_and_eLpNorm_le hg (b k)).2
  have ha : ∀ᵐ x, Tendsto (fun k => u k x) atTop (𝓝 (g x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hbr
      (hg.locallyIntegrable (by norm_num))
  let G := hg.toLp g
  let U := fun k => (hm k).toLp (u k)
  have hUG : ∀ k, ‖U k‖ ≤ ‖G‖ := by
    intro k
    simp only [U, G, Lp.norm_toLp]
    exact ENNReal.toReal_mono hg.eLpNorm_ne_top (hb k)
  have hsum : ∀ k, eLpNorm (u k + g) 2 volume = ENNReal.ofReal ‖U k + G‖ := by
    intro k
    rw [← MemLp.toLp_add (hm k) hg, Lp.norm_toLp,
      ENNReal.ofReal_toReal ((hm k).add hg).eLpNorm_ne_top]
  have h2G : eLpNorm (g + g) 2 volume = ENNReal.ofReal (2 * ‖G‖) := by
    have h : ‖G + G‖ = 2 * ‖G‖ := by rw [← two_smul ℝ G, norm_smul]; norm_num
    rw [← h, ← MemLp.toLp_add hg hg, Lp.norm_toLp, ENNReal.ofReal_toReal (hg.add hg).eLpNorm_ne_top]
  have hfatou : eLpNorm (g + g) 2 volume ≤ liminf (fun k => eLpNorm (u k + g) 2 volume) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => ((hm k).add hg).aestronglyMeasurable) (g + g)
      (hg.add hg).aestronglyMeasurable (ha.mono fun x hx => hx.add_const (g x))
  have hupper : ∀ k, eLpNorm (u k + g) 2 volume ≤ eLpNorm (g + g) 2 volume := by
    intro k
    rw [hsum, h2G]
    refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans ?_)
    linarith [hUG k]
  have hlim : Tendsto (fun k => ‖U k + G‖) atTop (𝓝 (2 * ‖G‖)) := by
    have h := tendsto_of_le_liminf_of_limsup_le hfatou
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hupper))
    have h' := (ENNReal.tendsto_toReal (hg.add hg).eLpNorm_ne_top).comp h
    simpa [Function.comp_def, hsum, h2G, ENNReal.toReal_ofReal, norm_nonneg] using h'
  have hsq : Tendsto (fun k => ‖U k - G‖ ^ 2) atTop (𝓝 0) := by
    have htop : Tendsto (fun k => 4 * ‖G‖ ^ 2 - ‖U k + G‖ ^ 2) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := 4 * ‖G‖ ^ 2)).sub (hlim.pow 2) using 1
      ring_nf
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) htop
    have hp := parallelogram_law_with_norm ℝ (U k) G
    nlinarith [hUG k, norm_nonneg (U k), norm_nonneg G]
  have hn : Tendsto (fun k => U k) atTop (𝓝 G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _), Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hm g hg).1 hn

end Bump

/-! ## Derivatives of a convolution -/

section Derivatives

variable [DecidableEq ι] {η : EuclideanSpace ℝ ι → ℝ} (hη : IsTest η)
  {f : EuclideanSpace ℝ ι → F} (hf : LocallyIntegrable f volume)

include hη

omit [DecidableEq ι] in
lemma isTest_reflect (x : EuclideanSpace ℝ ι) : IsTest fun y => η (x - y) where
  smooth := hη.smooth.comp (contDiff_const.sub contDiff_id)
  compact := hη.compact.comp_homeomorph ((Homeomorph.neg _).trans (Homeomorph.addLeft x))

private lemma partialDeriv_reflect (x y : EuclideanSpace ℝ ι) (i : ι) :
    partialDeriv i (fun y => η (x - y)) y = -partialDeriv i η (x - y) := by
  have h := ((hη.smooth.differentiable (by simp)) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change HasFDerivAt (fun y => η (x - y)) _ y at h
  simp [partialDeriv, h.fderiv]

include hf

lemma partialDeriv_convolution (i : ι) :
    partialDeriv i (η ⋆[lsmul ℝ ℝ, volume] f) = partialDeriv i η ⋆[lsmul ℝ ℝ, volume] f := by
  ext1 x
  have h := hη.compact.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hf
    (hη.smooth.of_le (by simp)) x
  have h1 := convolution_precompR_apply (lsmul ℝ ℝ).flip hf (hη.compact.fderiv ℝ)
    (hη.smooth.continuous_fderiv (by simp)) x (EuclideanSpace.single i 1)
  rw [convolution_flip] at h
  rw [partialDeriv, h.fderiv, h1, convolution_flip]
  rfl

omit [DecidableEq ι] in
lemma contDiff_convolution : ContDiff ℝ ∞ (η ⋆[lsmul ℝ ℝ, volume] f) :=
  hη.compact.contDiff_convolution_left (lsmul ℝ ℝ) hη.smooth hf

omit hf in
/-- The weak gradient passes through a convolution. -/
lemma partialDeriv_convolution_of_weak {g : ι → EuclideanSpace ℝ ι → F}
    (h : HasH1Gradient f g) (i : ι) :
    partialDeriv i (η ⋆[lsmul ℝ ℝ, volume] f) = η ⋆[lsmul ℝ ℝ, volume] g i := by
  rw [partialDeriv_convolution hη (h.memLp.locallyIntegrable (by norm_num))]
  ext1 x
  have h1 := h.weak _ (isTest_reflect hη x) i
  simp only [partialDeriv_reflect hη, neg_smul, integral_neg, neg_inj] at h1
  rw [convolution_eq_swap, convolution_eq_swap]
  exact h1

/-- At a point, convolution of a distributional Laplacian needs just the reflected
test centered at that point. This is also valid for an L² function without a weak gradient. -/
lemma laplacian_convolution_of_weak_at {l : EuclideanSpace ℝ ι → F}
    (x : EuclideanSpace ℝ ι)
    (h : ∫ y, Δ (fun z => η (x-z)) y • f y = ∫ y, η (x-y) • l y) :
    Δ (η ⋆[lsmul ℝ ℝ, volume] f) x = (η ⋆[lsmul ℝ ℝ, volume] l) x := by
  have hη2 : ∀ y, Δ (fun y => η (x - y)) y = ∑ i, partialDeriv i (partialDeriv i η) (x - y) := by
    intro y
    rw [laplacian_eq_sum_partialDeriv (isTest_reflect hη x).smooth]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : partialDeriv i (fun y => η (x - y)) = fun y => -partialDeriv i η (x - y) :=
      funext fun y => partialDeriv_reflect hη x y i
    have h2 := partialDeriv_reflect (hη.partialDeriv i) x y i
    rw [h1]
    unfold partialDeriv at h2 ⊢
    rw [fderiv_fun_neg]
    simp [h2]
  have h1 := h
  rw [laplacian_eq_sum_partialDeriv (contDiff_convolution hη hf)]
  simp only [partialDeriv_convolution hη hf, partialDeriv_convolution (hη.partialDeriv _) hf]
  simp only [hη2, Finset.sum_smul] at h1
  rw [integral_finsetSum] at h1
  · simp only [convolution_eq_swap]
    exact h1
  · intro i _
    exact ((hη.partialDeriv i).partialDeriv i).compact.convolutionExists_right (lsmul ℝ ℝ).flip hf
      ((hη.partialDeriv i).partialDeriv i).smooth.continuous x


omit hf in
/-- The weak Laplacian passes through a convolution. -/
private lemma laplacian_convolution_of_weak {g : ι → EuclideanSpace ℝ ι → F}
    {l : EuclideanSpace ℝ ι → F} (h : HasH2Laplacian f g l) :
    Δ (η ⋆[lsmul ℝ ℝ, volume] f) = η ⋆[lsmul ℝ ℝ, volume] l := by
  ext1 x
  exact laplacian_convolution_of_weak_at hη
    (h.hasH1Gradient.memLp.locallyIntegrable (by norm_num)) x (h.weak _ (isTest_reflect hη x))

end Derivatives

/-! ## The approximation -/

/-- A function in `H¹` is a limit of smooth functions whose partial derivatives converge in `L²` to
its weak gradient. If it is in `H²`, the Laplacians converge too. The supports stay within distance
one of the support of the limit, and bounds of the limit stay valid. -/
theorem HasH1Gradient.exists_smoothing [DecidableEq ι] [CompleteSpace F]
    {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F} (h : HasH1Gradient f g) :
    ∃ u : ℕ → EuclideanSpace ℝ ι → F, (∀ k, ContDiff ℝ ∞ (u k)) ∧
      L2Limit (Metric.cthickening 1 (tsupport f)) u f ∧
      (∀ i, L2Limit (Metric.cthickening 1 (tsupport f)) (fun k => partialDeriv i (u k)) (g i)) ∧
      (∀ l, HasH2Laplacian f g l →
        L2Limit (Metric.cthickening 1 (tsupport f)) (fun k => Δ (u k)) l) ∧
      (∀ C, (∀ᵐ x, ‖f x‖ ≤ C) → ∀ k x, ‖u k x‖ ≤ C) ∧
      (∀ i C, (∀ᵐ x, ‖g i x‖ ≤ C) → ∀ k x, ‖partialDeriv i (u k) x‖ ≤ C) ∧
      ∀ᵐ x, Tendsto (fun k => u k x) atTop (𝓝 (f x)) := by
  set K := Metric.cthickening 1 (tsupport f) with hK
  have hKc : IsClosed K := Metric.isClosed_cthickening
  let b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ ι) := fun k =>
    ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hr : Tendsto (fun k => (b k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbr : ∀ᶠ k in atTop, (b k).rOut ≤ 2 * (b k).rIn :=
    Eventually.of_forall fun k => by simp only [b]; linarith
  have hη : ∀ k, IsTest ((b k).normed volume) :=
    fun k => ⟨(b k).contDiff_normed, (b k).hasCompactSupport_normed⟩
  have hfl := h.memLp.locallyIntegrable (by norm_num)
  set u : ℕ → EuclideanSpace ℝ ι → F :=
    fun k => (b k).normed volume ⋆[lsmul ℝ ℝ, volume] f with hu
  have hsm : ∀ k, ContDiff ℝ ∞ (u k) := fun k => contDiff_convolution (hη k) hfl
  have hzero : ∀ k, ∀ x ∉ K, u k x = 0 := by
    intro k x hx
    by_contra hne
    refine hx ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hne
    have hy1 : ‖y‖ ≤ 1 := by
      rw [(b k).support_normed_eq] at hy
      have hy2 : ‖y‖ < 1 / ((k : ℝ) + 1) := by simpa [b] using hy
      refine hy2.le.trans ?_
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact Metric.mem_cthickening_of_dist_le (y + z) z 1 (tsupport f) (subset_closure hz)
      (by simpa using hy1)
  -- A limit in `L²` of functions that vanish outside `K` vanishes there almost everywhere.
  have key : ∀ {v : ℕ → EuclideanSpace ℝ ι → F} {w : EuclideanSpace ℝ ι → F},
      (∀ k, v k = (b k).normed volume ⋆[lsmul ℝ ℝ, volume] w) → MemLp w 2 volume →
      (∀ k, ∀ x ∉ K, v k x = 0) → L2Limit K v w := by
    intro v w hv hw h0
    have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hbr
      (hw.locallyIntegrable (by norm_num))
    refine ⟨fun k => ?_, hw, ?_, h0, ?_⟩
    · rw [hv]
      exact (memLp_convolution_and_eLpNorm_le hw (b k)).1
    · simp only [hv]
      exact tendsto_convolution hw hr hbr
    · filter_upwards [hae] with x hx hxK
      refine tendsto_nhds_unique hx ?_
      simp only [← hv, h0 _ x hxK]
      exact tendsto_const_nhds
  have hbound : ∀ {w : EuclideanSpace ℝ ι → F} {C : ℝ}, MemLp w 2 volume → (∀ᵐ x, ‖w x‖ ≤ C) →
      ∀ k x, ‖((b k).normed volume ⋆[lsmul ℝ ℝ, volume] w) x‖ ≤ C := fun hw hC k x =>
    mem_closedBall_zero_iff.1 (convolution_mem_closedBall (b k) hw.aestronglyMeasurable
      (by simpa only [mem_closedBall_zero_iff] using hC) x)
  refine ⟨u, hsm, key (fun _ => rfl) h.memLp hzero, fun i => ?_, fun l hl => ?_,
    fun C hC => hbound h.memLp hC, fun i C hC k x => by
      rw [partialDeriv_convolution_of_weak (hη k) h i]
      exact hbound (h.memLp_gradient i) hC k x,
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hbr hfl⟩
  · exact key (fun k => partialDeriv_convolution_of_weak (hη k) h i) (h.memLp_gradient i)
      fun k => partialDeriv_eq_zero_of_notMem hKc (hzero k) i
  · refine key (fun k => laplacian_convolution_of_weak (hη k) hl) hl.memLp_laplacian
      fun k x hx => ?_
    rw [laplacian_eq_sum_partialDeriv (hsm k)]
    exact Finset.sum_eq_zero fun i _ => partialDeriv_eq_zero_of_notMem hKc
      (partialDeriv_eq_zero_of_notMem hKc (hzero k) i) i x hx

end MolecularGround
