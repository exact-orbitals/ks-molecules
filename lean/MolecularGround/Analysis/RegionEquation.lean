module

public import MolecularGround.Analysis.LocalElliptic
public import MolecularGround.Analysis.HolomorphicAverages
public import MolecularGround.Analysis.WordLeibniz

/-!
# Testing an equation in a region with the solution itself

A function that solves a second order equation with constant complex coefficients weakly in an open
set, for real test functions, may be tested with its own conjugate times a smooth cutoff
(`IsRegionSolution.integral_conj_eq_zero`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Set (EuclideanSpace ℝ ι)}
  {a : ι → ℂ} {ψ V : EuclideanSpace ℝ ι → ℂ} {g : ι → EuclideanSpace ℝ ι → ℂ}

/-- `ψ` solves `-½ ∑ aₚ ∂ₚ² ψ + V ψ = 0` weakly in `Ω`, with the weak gradient `g`. -/
structure IsRegionSolution (Ω : Set (EuclideanSpace ℝ ι)) (a : ι → ℂ)
    (V ψ : EuclideanSpace ℝ ι → ℂ) (g : ι → EuclideanSpace ℝ ι → ℂ) : Prop where
  memLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp ψ 2 (volume.restrict K)
  memLp_gradient : ∀ K, IsCompact K → K ⊆ Ω → ∀ p, MemLp (g p) 2 (volume.restrict K)
  weak : ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → tsupport η ⊆ Ω → ∀ p,
    ∫ x, partialDeriv p η x • ψ x = -∫ x, η x • g p x
  measurable : AEStronglyMeasurable V (volume.restrict Ω)
  bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ M, ∀ x ∈ K, ‖V x‖ ≤ M
  equation : ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → tsupport η ⊆ Ω →
    ∫ x, (1 / 2 * ∑ p, a p * (partialDeriv p η x * g p x) + V x * (η x * ψ x)) = 0

omit [DecidableEq ι] in
/-- A function in `L²` on compact subsets of `Ω` times a bounded function with compact support. -/
lemma memLp_mul_of_compact {f b : EuclideanSpace ℝ ι → ℂ} {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hf : MemLp f 2 (volume.restrict K))
    (hb : AEStronglyMeasurable b (volume.restrict K)) {M : ℝ} (hM : ∀ x ∈ K, ‖b x‖ ≤ M)
    (hbK : ∀ x ∉ K, b x = 0) : MemLp (fun x => b x * f x) 2 volume := by
  have h1 : MemLp (fun x => b x * f x) 2 (volume.restrict K) := by
    refine MemLp.of_le_mul (c := M) hf (hb.mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  have h2 := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 h1
  rwa [indicator_eq_self.2 fun x hx => by_contra fun h => hx (by simp [hbK x h])] at h2

omit [DecidableEq ι] in
lemma integrable_mul_of_memLp {f w : EuclideanSpace ℝ ι → ℂ} (hf : MemLp f 2 volume)
    (hw : MemLp w 2 volume) : Integrable fun x => f x * w x :=
  MemLp.integrable_mul (p := 2) (q := 2) hf hw

omit [DecidableEq ι] in
lemma IsTest.exists_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ ι → F} (hf : IsTest f) : ∃ M, ∀ x, ‖f x‖ ≤ M :=
  hf.compact.exists_bound_of_continuous hf.smooth.continuous

omit [DecidableEq ι] in
/-- Limits in `L²` pass to averages. -/
lemma L2Limit.tendsto_average {K : Set (EuclideanSpace ℝ ι)} {v : ℕ → EuclideanSpace ℝ ι → ℂ}
    {f b : EuclideanSpace ℝ ι → ℂ} (h : L2Limit K v f) (hb : MemLp b 2 volume) :
    Tendsto (fun k => ∫ x, b x * v k x) atTop (𝓝 (∫ x, b x * f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ k, ‖(∫ x, b x * v k x) - ∫ x, b x * f x‖ ≤
      (eLpNorm b 2 volume).toReal * (eLpNorm (v k - f) 2 volume).toReal := fun k => by
    have h2 := norm_integral_mul_le hb ((h.memLp k).sub h.memLp_limit)
    rw [← integral_sub (integrable_mul_of_memLp hb (h.memLp k))
      (integrable_mul_of_memLp hb h.memLp_limit)]
    simpa only [Pi.sub_apply, mul_sub] using h2
  have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.tendsto).const_mul
    (eLpNorm b 2 volume).toReal
  rw [ENNReal.toReal_zero, mul_zero] at h3
  exact squeeze_zero (fun k => norm_nonneg _) h1 h3

namespace IsRegionSolution

variable (h : IsRegionSolution Ω a V ψ g)
include h

/-- A cutoff of the solution lies in `H¹`. -/
lemma hasH1Gradient_smul {ζ : EuclideanSpace ℝ ι → ℝ} (hζ : IsTest ζ) (hs : tsupport ζ ⊆ Ω) :
    HasH1Gradient (fun x => ζ x • ψ x) fun p x => ζ x • g p x + partialDeriv p ζ x • ψ x := by
  have hK := hζ.compact.isCompact
  have hd := fun p => hζ.partialDeriv p
  have hds : ∀ p, tsupport (partialDeriv p ζ) ⊆ tsupport ζ := tsupport_partialDeriv ζ
  -- A smooth real function with support in the support of `ζ` times a function in `L²` there.
  have h1 : ∀ {b : EuclideanSpace ℝ ι → ℝ}, IsTest b → tsupport b ⊆ tsupport ζ →
      ∀ {f : EuclideanSpace ℝ ι → ℂ}, MemLp f 2 (volume.restrict (tsupport ζ)) →
        MemLp (fun x => b x • f x) 2 volume := by
    intro b hb hbs f hf
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    simp only [Complex.real_smul]
    exact memLp_mul_of_compact hK hf
      (Complex.continuous_ofReal.comp hb.smooth.continuous).aestronglyMeasurable
      (fun x _ => by simpa using hM x)
      fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h2 => hx (hbs h2)]
  have hψ := h.memLp _ hK hs
  have hg := h.memLp_gradient _ hK hs
  refine ⟨h1 hζ subset_rfl hψ, fun p => (h1 hζ subset_rfl (hg p)).add (h1 (hd p) (hds p) hψ),
    fun η hη p => ?_⟩
  have h2 : IsTest fun x => η x * ζ x := ⟨hη.smooth.mul hζ.smooth, hη.compact.mul_right⟩
  have h3 := h.weak _ h2 (tsupport_mul_subset_right.trans hs) p
  have h4 : ∀ x, partialDeriv p (fun x => η x * ζ x) x =
      η x * partialDeriv p ζ x + partialDeriv p η x * ζ x := fun x =>
    partialDeriv_mul (hη.smooth.differentiable (by simp) x)
      (hζ.smooth.differentiable (by simp) x) p
  have i1 : Integrable fun x => (η x * partialDeriv p ζ x) • ψ x := by
    simpa only [smul_smul] using L2Limit.integrable_smul hη.memLp (h1 (hd p) (hds p) hψ)
  have i2 : Integrable fun x => (partialDeriv p η x * ζ x) • ψ x := by
    simpa only [smul_smul] using L2Limit.integrable_smul (hη.partialDeriv p).memLp
      (h1 hζ subset_rfl hψ)
  have i3 : Integrable fun x => (η x * ζ x) • g p x := by
    simpa only [smul_smul] using L2Limit.integrable_smul hη.memLp (h1 hζ subset_rfl (hg p))
  simp only [h4, add_smul] at h3
  rw [integral_add i1 i2] at h3
  simp only [smul_add, smul_smul]
  rw [integral_add i3 i1, neg_add, ← h3]
  abel

/-- **The solution itself in the weak equation.** The test function is `m ψ̄` with a smooth complex
function `m` with compact support in the region. -/
theorem integral_conj_eq_zero (hΩ : IsOpen Ω) {m : EuclideanSpace ℝ ι → ℂ} (hm : IsTest m)
    (hs : tsupport m ⊆ Ω) :
    Integrable (fun x => 1 / 2 * ∑ p, a p * ((partialDeriv p m x * starRingEnd ℂ (ψ x) +
      m x * starRingEnd ℂ (g p x)) * g p x) + V x * (m x * starRingEnd ℂ (ψ x) * ψ x)) ∧
    ∫ x, (1 / 2 * ∑ p, a p * ((partialDeriv p m x * starRingEnd ℂ (ψ x) +
      m x * starRingEnd ℂ (g p x)) * g p x) + V x * (m x * starRingEnd ℂ (ψ x) * ψ x)) = 0 := by
  have hK := hm.compact.isCompact
  obtain ⟨ζ, z1, z2, -, U, z3, z4, z5⟩ := exists_cutoff_eq_one hΩ hK hs
  have hH := h.hasH1Gradient_smul z1 z2
  set f : EuclideanSpace ℝ ι → ℂ := fun x => ζ x • ψ x with hf
  set G : ι → EuclideanSpace ℝ ι → ℂ := fun p x => ζ x • g p x + partialDeriv p ζ x • ψ x with hG
  have e1 : ∀ x ∈ tsupport m, f x = ψ x := fun x hx => by simp [hf, z5 x (z4 hx)]
  have e2 : ∀ x ∈ tsupport m, ∀ p, G p x = g p x := fun x hx p => by
    simp [hG, z5 x (z4 hx), partialDeriv_eq_zero_of_eq_one z3 z5 (z4 hx)]
  -- Bounded factors with support in the support of `m`.
  have hdm := fun p => hm.partialDeriv p
  have hdms : ∀ p, tsupport (partialDeriv p m) ⊆ tsupport m := tsupport_partialDeriv m
  obtain ⟨MV, hMV⟩ := h.bounded _ hK hs
  have hVm := h.measurable.mono_measure (Measure.restrict_mono hs le_rfl)
  have b1 : ∀ {b : EuclideanSpace ℝ ι → ℂ}, IsTest b → tsupport b ⊆ tsupport m →
      ∀ {w : EuclideanSpace ℝ ι → ℂ}, MemLp w 2 volume → MemLp (fun x => b x * w x) 2 volume := by
    intro b hb hbs w hw
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    exact memLp_mul_of_compact hK (hw.restrict _) hb.smooth.continuous.aestronglyMeasurable
      (fun x _ => hM x) fun x hx => image_eq_zero_of_notMem_tsupport fun h2 => hx (hbs h2)
  have b2 : ∀ {b : EuclideanSpace ℝ ι → ℂ}, IsTest b → tsupport b ⊆ tsupport m →
      ∀ {w : EuclideanSpace ℝ ι → ℂ}, MemLp w 2 volume →
        MemLp (fun x => V x * b x * w x) 2 volume := by
    intro b hb hbs w hw
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    refine memLp_mul_of_compact (M := MV * M) hK (hw.restrict _)
      (hVm.mul hb.smooth.continuous.aestronglyMeasurable) (fun x hx => ?_) fun x hx => ?_
    · rw [norm_mul]
      exact mul_le_mul (hMV x hx) (hM x) (norm_nonneg _) ((norm_nonneg _).trans (hMV x hx))
    · rw [image_eq_zero_of_notMem_tsupport fun h2 => hx (hbs h2), mul_zero]
  have i1 : ∀ {b : EuclideanSpace ℝ ι → ℂ}, IsTest b → ∀ {w : EuclideanSpace ℝ ι → ℂ},
      MemLp w 2 volume → Integrable fun x => b x * w x := fun hb _ hw =>
    integrable_mul_of_memLp hb.memLp hw
  have i2 : ∀ {b : EuclideanSpace ℝ ι → ℂ}, IsTest b → tsupport b ⊆ tsupport m →
      Integrable fun x => V x * b x * f x := by
    intro b hb hbs
    refine (L2Limit.integrable_smul z1.memLp (b2 hb hbs hH.memLp)).congr
      (Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ tsupport m
    · rw [z5 x (z4 hx), one_smul]
    · simp [image_eq_zero_of_notMem_tsupport fun h2 => hx (hbs h2)]
  -- The equation for real test functions, and then for complex ones.
  have real_eq : ∀ {b : EuclideanSpace ℝ ι → ℝ}, IsTest b → tsupport b ⊆ tsupport m →
      (1 / 2 * ∑ p, a p * ∫ x, ((partialDeriv p b x : ℝ) : ℂ) * G p x) +
        ∫ x, V x * (b x : ℂ) * f x = 0 := by
    intro b hb hbs
    have hbc : IsTest fun x => (b x : ℂ) := ⟨Complex.ofRealCLM.contDiff.comp hb.smooth,
      hb.compact.comp_left Complex.ofReal_zero⟩
    have hbd : ∀ p, IsTest fun x => ((partialDeriv p b x : ℝ) : ℂ) := fun p =>
      ⟨Complex.ofRealCLM.contDiff.comp (hb.partialDeriv p).smooth,
        (hb.partialDeriv p).compact.comp_left Complex.ofReal_zero⟩
    have hbcs : tsupport (fun x => (b x : ℂ)) ⊆ tsupport m :=
      (tsupport_comp_subset Complex.ofReal_zero b).trans hbs
    have j1 : ∀ p, Integrable fun x => a p * (((partialDeriv p b x : ℝ) : ℂ) * G p x) := fun p =>
      (i1 (hbd p) (hH.memLp_gradient p)).const_mul _
    rw [← h.equation b hb (hbs.trans hs)]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun p _ => j1 p, ← integral_const_mul,
      ← integral_add ((integrable_finsetSum _ fun p _ => j1 p).const_mul _) (i2 hbc hbcs)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ tsupport m
    · simp only [e1 x hx, e2 x hx, mul_assoc]
    · have h0 : b x = 0 := image_eq_zero_of_notMem_tsupport fun h2 => hx (hbs h2)
      have h1 : ∀ p, partialDeriv p b x = 0 := fun p =>
        image_eq_zero_of_notMem_tsupport fun h2 => hx (hbs (tsupport_partialDeriv b p h2))
      simp [h0, h1]
  have hclm : ∀ (L : ℂ →L[ℝ] ℝ) {η : EuclideanSpace ℝ ι → ℂ}, IsTest η → ∀ p x,
      partialDeriv p (fun y => L (η y)) x = L (partialDeriv p η x) := fun L η hη p x => by
    have h1 := L.hasFDerivAt.comp x (hη.smooth.differentiable (by simp) x).hasFDerivAt
    change HasFDerivAt (fun y => L (η y)) _ x at h1
    rw [partialDeriv, h1.fderiv]
    rfl
  have complex_eq : ∀ {η : EuclideanSpace ℝ ι → ℂ}, IsTest η → tsupport η ⊆ tsupport m →
      (1 / 2 * ∑ p, a p * ∫ x, partialDeriv p η x * G p x) + ∫ x, V x * η x * f x = 0 := by
    intro η hη hηs
    have hL : ∀ L : ℂ →L[ℝ] ℝ, IsTest (fun x => L (η x)) ∧
        tsupport (fun x => L (η x)) ⊆ tsupport m := fun L =>
      ⟨⟨L.contDiff.comp hη.smooth, hη.compact.comp_left (map_zero L)⟩,
        (tsupport_comp_subset (map_zero L) η).trans hηs⟩
    have hLc : ∀ {b : EuclideanSpace ℝ ι → ℝ}, IsTest b → IsTest fun x => (b x : ℂ) := fun hb =>
      ⟨Complex.ofRealCLM.contDiff.comp hb.smooth, hb.compact.comp_left Complex.ofReal_zero⟩
    have hLs : ∀ {b : EuclideanSpace ℝ ι → ℝ}, tsupport b ⊆ tsupport m →
        tsupport (fun x => (b x : ℂ)) ⊆ tsupport m := fun {b} hbs =>
      (tsupport_comp_subset Complex.ofReal_zero b).trans hbs
    obtain ⟨r1, r2⟩ := hL Complex.reCLM
    obtain ⟨s1, s2⟩ := hL Complex.imCLM
    have h1 := real_eq r1 r2
    have h2 := real_eq s1 s2
    have h3 : ∀ p, ∫ x, partialDeriv p η x * G p x =
        (∫ x, ((partialDeriv p (fun x => Complex.reCLM (η x)) x : ℝ) : ℂ) * G p x) +
          Complex.I * ∫ x, ((partialDeriv p (fun x => Complex.imCLM (η x)) x : ℝ) : ℂ) * G p x := by
      intro p
      rw [← integral_const_mul, ← integral_add (i1 (hLc (r1.partialDeriv p)) (hH.memLp_gradient p))
        ((i1 (hLc (s1.partialDeriv p)) (hH.memLp_gradient p)).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [hclm _ hη, hclm _ hη]
      conv_lhs => rw [← Complex.re_add_im (partialDeriv p η x)]
      simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      ring
    have h4 : ∫ x, V x * η x * f x = (∫ x, V x * (Complex.reCLM (η x) : ℂ) * f x) +
        Complex.I * ∫ x, V x * (Complex.imCLM (η x) : ℂ) * f x := by
      rw [← integral_const_mul, ← integral_add (i2 (hLc r1) (hLs r2))
        ((i2 (hLc s1) (hLs s2)).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      conv_lhs => rw [← Complex.re_add_im (η x)]
      simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      ring
    rw [h4]
    simp only [h3, mul_add, Finset.sum_add_distrib]
    have h5 : ∀ w : ι → ℂ, ∑ p, a p * (Complex.I * w p) = Complex.I * ∑ p, a p * w p := fun w => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h5]
    linear_combination h1 + Complex.I * h2
  -- Smooth functions that converge to the conjugate of the solution.
  obtain ⟨v, v1, v2, v3, -⟩ := (hH.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ)).exists_smoothing
  have hk : ∀ k, 1 / 2 * ∑ p, a p * ((∫ x, (partialDeriv p m x * G p x) * v k x) +
      ∫ x, (m x * G p x) * partialDeriv p (v k) x) + ∫ x, (V x * m x * f x) * v k x = 0 := by
    intro k
    have c1 : IsTest fun x => m x * v k x := ⟨hm.smooth.mul (v1 k), hm.compact.mul_right⟩
    rw [← complex_eq c1 tsupport_mul_subset_left]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← integral_add]
      · congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        rw [partialDeriv_mul_complex (hm.smooth.differentiable (by simp) x)
          ((v1 k).differentiable (by simp) x)]
        ring
      · exact integrable_mul_of_memLp (b1 (hdm p) (hdms p) (hH.memLp_gradient p)) (v2.memLp k)
      · exact integrable_mul_of_memLp (b1 hm subset_rfl (hH.memLp_gradient p)) ((v3 p).memLp k)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      ring
  have l1 : Tendsto (fun k => 1 / 2 * ∑ p, a p * ((∫ x, (partialDeriv p m x * G p x) * v k x) +
      ∫ x, (m x * G p x) * partialDeriv p (v k) x) + ∫ x, (V x * m x * f x) * v k x) atTop
      (𝓝 (1 / 2 * ∑ p, a p * ((∫ x, (partialDeriv p m x * G p x) * Complex.conjCLE (f x)) +
      ∫ x, (m x * G p x) * Complex.conjCLE (G p x)) +
        ∫ x, (V x * m x * f x) * Complex.conjCLE (f x))) := by
    refine (tendsto_const_nhds.mul (tendsto_finsetSum _ fun p _ => tendsto_const_nhds.mul
      ((v2.tendsto_average (b1 (hdm p) (hdms p) (hH.memLp_gradient p))).add
        ((v3 p).tendsto_average (b1 hm subset_rfl (hH.memLp_gradient p)))))).add
      (v2.tendsto_average (b2 hm subset_rfl hH.memLp))
  have l2 := tendsto_nhds_unique (l1.congr hk) tendsto_const_nhds
  -- One integral, and the solution in the place of its cutoff.
  have hfc : MemLp (fun x => Complex.conjCLE (f x)) 2 volume :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hH.memLp
  have hGc : ∀ p, MemLp (fun x => Complex.conjCLE (G p x)) 2 volume := fun p =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hH.memLp_gradient p)
  have k1 : ∀ p, Integrable fun x => (partialDeriv p m x * G p x) * Complex.conjCLE (f x) :=
    fun p => integrable_mul_of_memLp (b1 (hdm p) (hdms p) (hH.memLp_gradient p)) hfc
  have k2 : ∀ p, Integrable fun x => (m x * G p x) * Complex.conjCLE (G p x) :=
    fun p => integrable_mul_of_memLp (b1 hm subset_rfl (hH.memLp_gradient p)) (hGc p)
  have k3 : Integrable fun x => (V x * m x * f x) * Complex.conjCLE (f x) :=
    integrable_mul_of_memLp (b2 hm subset_rfl hH.memLp) hfc
  have k4 : ∀ p, Integrable fun x => a p * ((partialDeriv p m x * G p x) * Complex.conjCLE (f x) +
      (m x * G p x) * Complex.conjCLE (G p x)) := fun p => ((k1 p).add (k2 p)).const_mul _
  have k5 := ((integrable_finsetSum Finset.univ fun p _ => k4 p).const_mul (1 / 2 : ℂ)).add k3
  have k6 : ∀ x, 1 / 2 * ∑ p, a p * ((partialDeriv p m x * G p x) * Complex.conjCLE (f x) +
      (m x * G p x) * Complex.conjCLE (G p x)) + (V x * m x * f x) * Complex.conjCLE (f x) =
      1 / 2 * ∑ p, a p * ((partialDeriv p m x * starRingEnd ℂ (ψ x) +
      m x * starRingEnd ℂ (g p x)) * g p x) + V x * (m x * starRingEnd ℂ (ψ x) * ψ x) := by
    intro x
    by_cases hx : x ∈ tsupport m
    · simp only [e1 x hx, e2 x hx, Complex.conjCLE_apply]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun p _ => by ring
      · ring
    · have h0 : m x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h1 : ∀ p, partialDeriv p m x = 0 := fun p =>
        image_eq_zero_of_notMem_tsupport fun h2 => hx (hdms p h2)
      simp [h0, h1]
  refine ⟨k5.congr (Eventually.of_forall k6), ?_⟩
  rw [← l2, ← integral_congr_ae (Eventually.of_forall k6)]
  rw [integral_add ((integrable_finsetSum Finset.univ fun p _ => k4 p).const_mul _) k3,
    integral_const_mul, integral_finsetSum _ fun p _ => k4 p]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, integral_add (k1 p) (k2 p)]

end IsRegionSolution

end MolecularGround
