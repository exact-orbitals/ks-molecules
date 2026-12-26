module

public import MolecularGround.Analysis.Cutoffs
public import MolecularGround.Analysis.Modulus

/-!
# Functions that are locally in `H¹`

`IsLocalH1 Ω f g` says that on every compact subset of the open set `Ω` the function `f` is bounded
and its weak gradient `g` is in `L²`. These functions form an algebra: a bilinear map of two of them
is one of them, with the product rule (`IsLocalH1.bilin`), and so is a smooth function of one of
them (`IsLocalH1.comp`). With compact support they are in `H¹` (`IsLocalH1.hasH1Gradient`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public section

namespace MolecularGround

variable {F F₁ F₂ F₃ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃] [CompleteSpace F₃]
  {Ω : Set R3}

/-- `f` is in `Lᵖ` on every compact subset of `Ω`. -/
def LocallyMemLp {F : Type*} [NormedAddCommGroup F] (Ω : Set R3) (f : R3 → F) (p : ℝ≥0∞) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → MemLp f p (volume.restrict K)

/-- `g` is the weak gradient of `f` on `Ω`. -/
def HasWeakGradientOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set R3)
    (f : R3 → F) (g : Fin 3 → R3 → F) : Prop :=
  ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ Ω → ∀ i,
    ∫ x, partialDeriv i η x • f x = -∫ x, η x • g i x

/-- On compact subsets of `Ω` the function `f` is bounded and its weak gradient `g` is in `L²`. -/
structure IsLocalH1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set R3) (f : R3 → F)
    (g : Fin 3 → R3 → F) : Prop where
  bounded : LocallyMemLp Ω f ∞
  gradient : ∀ i, LocallyMemLp Ω (g i) 2
  weak : HasWeakGradientOn Ω f g

/-! ## Local integrability -/

namespace LocallyMemLp

variable {E E₁ E₂ E₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
  [NormedSpace ℝ E₃] {p q r : ℝ≥0∞} {f f' : R3 → E}

omit [NormedSpace ℝ E]

lemma mono_exponent (h : LocallyMemLp Ω f p) (hq : q ≤ p) : LocallyMemLp Ω f q :=
  fun K hK hc => have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
    (h K hK hc).mono_exponent hq

lemma mono_set {Ω' : Set R3} (h : LocallyMemLp Ω f p) (hΩ : Ω' ⊆ Ω) : LocallyMemLp Ω' f p :=
  fun K hK hc => h K (hK.trans hΩ) hc

/-- Bilinear maps, by Hölder's inequality. -/
lemma bilin (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : R3 → E₁} {f' : R3 → E₂} (h : LocallyMemLp Ω f p)
    (h' : LocallyMemLp Ω f' q) [ENNReal.HolderTriple p q r] :
    LocallyMemLp Ω (fun x => B (f x) (f' x)) r := fun K hK hc =>
  MemLp.of_bilin (fun a b => B a b) ‖B‖₊ (h K hK hc) (h' K hK hc)
    B.isBoundedBilinearMap.continuous (ae_of_all _ fun x => by
      exact_mod_cast B.le_opNorm₂ (f x) (f' x))

lemma add (h : LocallyMemLp Ω f p) (h' : LocallyMemLp Ω f' p) :
    LocallyMemLp Ω (fun x => f x + f' x) p := fun K hK hc => (h K hK hc).add (h' K hK hc)

lemma sub (h : LocallyMemLp Ω f p) (h' : LocallyMemLp Ω f' p) :
    LocallyMemLp Ω (fun x => f x - f' x) p := fun K hK hc => (h K hK hc).sub (h' K hK hc)

lemma of_memLp (h : MemLp f p volume) : LocallyMemLp Ω f p := fun _ _ _ => h.restrict _

lemma norm (h : LocallyMemLp Ω f p) : LocallyMemLp Ω (fun x => ‖f x‖) p :=
  fun K hK hc => (h K hK hc).norm

lemma of_continuousOn (h : ContinuousOn f Ω) :
    LocallyMemLp Ω f p := fun K hK hc => by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (h.mono hK)
  exact MemLp.of_bound ((h.mono hK).aestronglyMeasurable hc.measurableSet) C
    ((ae_restrict_iff' hc.measurableSet).2 (ae_of_all _ hC))

/-- A continuous factor with compact support in `Ω`. -/
lemma memLp_smul [NormedSpace ℝ E] (h : LocallyMemLp Ω f p) {ζ : R3 → ℝ} (hζ : Continuous ζ)
    (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ Ω) : MemLp (fun x => ζ x • f x) p volume := by
  have h1 : (fun x => ζ x • f x) = (tsupport ζ).indicator fun x => ζ x • f x := by
    ext x
    by_cases hx : x ∈ tsupport ζ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [h1, memLp_indicator_iff_restrict (isClosed_tsupport ζ).measurableSet.nullMeasurableSet]
  exact MemLp.smul (hζ.memLp_top_of_hasCompactSupport hc _) (h _ hs hc.isCompact)

/-- The integral against a test function. -/
lemma integrable_smul [NormedSpace ℝ E] (h : LocallyMemLp Ω f p) (hp : 1 ≤ p) {ζ : R3 → ℝ}
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ Ω) :
    Integrable fun x => ζ x • f x :=
  memLp_one_iff_integrable.1 ((h.mono_exponent hp).memLp_smul hζ hc hs)

lemma mul {f : R3 → ℝ} {f' : R3 → ℝ} (h : LocallyMemLp Ω f p) (h' : LocallyMemLp Ω f' q)
    [ENNReal.HolderTriple p q r] : LocallyMemLp Ω (fun x => f x * f' x) r :=
  h.bilin (ContinuousLinearMap.mul ℝ ℝ) h'

omit [CompleteSpace F] in
lemma inner {f f' : R3 → F} (h : LocallyMemLp Ω f p) (h' : LocallyMemLp Ω f' q)
    [ENNReal.HolderTriple p q r] : LocallyMemLp Ω (fun x => ⟪f x, f' x⟫_ℝ) r :=
  h.bilin (innerSL ℝ) h'

omit [CompleteSpace F] in
lemma sq_norm {f : R3 → F} (h : LocallyMemLp Ω f 2) : LocallyMemLp Ω (fun x => ‖f x‖ ^ 2) 1 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact h.inner h

lemma sum {κ : Type*} {s : Finset κ} {f : κ → R3 → E} (h : ∀ i ∈ s, LocallyMemLp Ω (f i) p) :
    LocallyMemLp Ω (fun x => ∑ i ∈ s, f i x) p :=
  fun K hK hc => memLp_finsetSum s fun i hi => h i hi K hK hc

lemma const_mul {f : R3 → ℝ} (h : LocallyMemLp Ω f p) (c : ℝ) :
    LocallyMemLp Ω (fun x => c * f x) p :=
  fun K hK hc => (h K hK hc).const_mul c

lemma clm {f : R3 → E₁} (L : E₁ →L[ℝ] E₂)
    (h : LocallyMemLp Ω f p) : LocallyMemLp Ω (fun x => L (f x)) p :=
  fun K hK hc => L.comp_memLp' (h K hK hc)

lemma of_locallyIntegrable (h : LocallyIntegrable f volume) : LocallyMemLp Ω f 1 :=
  fun _ _ hc => memLp_one_iff_integrable.2 (h.integrableOn_isCompact hc)

/-- A function that vanishes outside a compact set. -/
lemma memLp_of_eq_zero (h : LocallyMemLp Set.univ f p) {K : Set R3} (hK : IsCompact K)
    (h0 : ∀ᵐ x, x ∉ K → f x = 0) : MemLp f p volume := by
  have h1 := h K (Set.subset_univ K) hK
  rw [← memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet] at h1
  refine h1.ae_eq (h0.mono fun x hx => ?_)
  by_cases hx' : x ∈ K
  · rw [Set.indicator_of_mem hx']
  · rw [Set.indicator_of_notMem hx', hx hx']

lemma integrable_of_eq_zero (h : LocallyMemLp Set.univ f 1) {K : Set R3} (hK : IsCompact K)
    (h0 : ∀ᵐ x, x ∉ K → f x = 0) : Integrable f :=
  memLp_one_iff_integrable.1 (h.memLp_of_eq_zero hK h0)

end LocallyMemLp

/-! ## The product rule -/

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
/-- Limits in `L²` of both factors of a bilinear map. -/
lemma L2Limit.tendsto_integral_bilin (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {K K' : Set R3}
    {u : ℕ → R3 → F₁} {w : ℕ → R3 → F₂} {f : R3 → F₁} {g : R3 → F₂} (h : L2Limit K u f)
    (h' : L2Limit K' w g) {η : R3 → ℝ} (hη : IsTest η) :
    Tendsto (fun k => ∫ x, η x • B (u k x) (w k x)) atTop (𝓝 (∫ x, η x • B (f x) (g x))) := by
  obtain ⟨C, hC⟩ := hη.compact.exists_bound_of_continuous hη.smooth.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hi : ∀ {a : R3 → F₁} {b : R3 → F₂}, MemLp a 2 volume → MemLp b 2 volume →
      Integrable fun x => η x • B (a x) (b x) := fun ha hb =>
    ((LocallyMemLp.of_memLp (Ω := Set.univ) ha).bilin (r := 1) B (.of_memLp hb)).integrable_smul
      le_rfl hη.smooth.continuous hη.compact (Set.subset_univ _)
  obtain ⟨j1, l1⟩ := tendsto_integral_mul_norm_sub h h'.memLp_limit.norm
  obtain ⟨j2, l2⟩ := tendsto_integral_mul_norm_sub h' h.memLp_limit.norm
  have j3 := fun k => ((h.memLp k).sub h.memLp_limit).integrable_norm_pow two_ne_zero
  have j4 := fun k => ((h'.memLp k).sub h'.memLp_limit).integrable_norm_pow two_ne_zero
  simp only [Pi.sub_apply] at j3 j4
  have l := (((l1.add l2).add h.tendsto_integral_sq_sub).add h'.tendsto_integral_sq_sub).const_mul
    (C * ‖B‖)
  simp only [add_zero, mul_zero] at l
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) l)
  have j5 : Integrable fun x => ‖g x‖ * ‖u k x - f x‖ + ‖f x‖ * ‖w k x - g x‖ := (j1 k).add (j2 k)
  have j6 : Integrable fun x => ‖g x‖ * ‖u k x - f x‖ + ‖f x‖ * ‖w k x - g x‖ +
      ‖u k x - f x‖ ^ 2 := j5.add (j3 k)
  rw [← integral_sub (hi (h.memLp k) (h'.memLp k)) (hi h.memLp_limit h'.memLp_limit),
    ← integral_add (j1 k) (j2 k), ← integral_add j5 (j3 k), ← integral_add j6 (j4 k),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((j6.add (j4 k)).const_mul _) (ae_of_all _ fun x => ?_)
  have e : η x • B (u k x) (w k x) - η x • B (f x) (g x) = η x • (B (u k x - f x) (w k x - g x) +
      B (u k x - f x) (g x) + B (f x) (w k x - g x)) := by
    rw [← smul_sub]
    simp only [map_sub, sub_apply]
    congr 1
    abel
  rw [e, norm_smul, mul_assoc C]
  refine mul_le_mul (hC x) ((norm_add₃_le).trans ?_) (norm_nonneg _) hC0
  have n1 := B.le_opNorm₂ (u k x - f x) (w k x - g x)
  have n2 := B.le_opNorm₂ (u k x - f x) (g x)
  have n3 := B.le_opNorm₂ (f x) (w k x - g x)
  have n4 := two_mul_le_add_sq ‖u k x - f x‖ ‖w k x - g x‖
  have n5 : 0 ≤ ‖u k x - f x‖ * ‖w k x - g x‖ := by positivity
  nlinarith [norm_nonneg B]

omit [CompleteSpace F] in
/-- A cutoff of a function whose weak gradient is locally in `L²`. -/
lemma HasWeakGradientOn.hasH1Gradient_smul {f : R3 → F} {g : Fin 3 → R3 → F}
    (h : HasWeakGradientOn Ω f g) (hf : LocallyMemLp Ω f 2) (hg : ∀ i, LocallyMemLp Ω (g i) 2)
    {ζ : R3 → ℝ} (hζ : IsTest ζ) (hs : tsupport ζ ⊆ Ω) :
    HasH1Gradient (fun x => ζ x • f x) fun i x => ζ x • g i x + partialDeriv i ζ x • f x := by
  have hd := fun i => hζ.partialDeriv i
  have hds : ∀ i, tsupport (partialDeriv i ζ) ⊆ Ω := fun i => (tsupport_partialDeriv ζ i).trans hs
  refine ⟨hf.memLp_smul hζ.smooth.continuous hζ.compact hs, fun i =>
    ((hg i).memLp_smul hζ.smooth.continuous hζ.compact hs).add
      (hf.memLp_smul (hd i).smooth.continuous (hd i).compact (hds i)), fun η hη i => ?_⟩
  have h1 : IsTest fun x => η x * ζ x := ⟨hη.smooth.mul hζ.smooth, hη.compact.mul_right⟩
  have h2 := h _ h1 ((tsupport_mul_subset_right).trans hs) i
  have h3 : ∀ x, partialDeriv i (fun x => η x * ζ x) x =
      η x * partialDeriv i ζ x + partialDeriv i η x * ζ x := fun x =>
    partialDeriv_mul (hη.smooth.differentiable (by simp) x)
      (hζ.smooth.differentiable (by simp) x) i
  have i1 : Integrable fun x => (η x * partialDeriv i ζ x) • f x :=
    hf.integrable_smul one_le_two (hη.smooth.continuous.mul (hd i).smooth.continuous)
      hη.compact.mul_right ((tsupport_mul_subset_right).trans (hds i))
  have i2 : Integrable fun x => (partialDeriv i η x * ζ x) • f x :=
    hf.integrable_smul one_le_two ((hη.partialDeriv i).smooth.continuous.mul hζ.smooth.continuous)
      (hη.partialDeriv i).compact.mul_right ((tsupport_mul_subset_right).trans hs)
  have i3 : Integrable fun x => (η x * ζ x) • g i x :=
    (hg i).integrable_smul one_le_two h1.smooth.continuous h1.compact
      ((tsupport_mul_subset_right).trans hs)
  simp only [h3, add_smul] at h2
  rw [integral_add i1 i2] at h2
  simp only [smul_add, smul_smul]
  rw [integral_add i3 i1, neg_add, ← h2]
  abel

/-- **The product rule** for a bilinear map of two functions whose weak gradients are locally in
`L²`. -/
theorem HasWeakGradientOn.bilin (hΩ : IsOpen Ω) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : R3 → F₁}
    {df : Fin 3 → R3 → F₁} {g : R3 → F₂} {dg : Fin 3 → R3 → F₂} (h : HasWeakGradientOn Ω f df)
    (hf : LocallyMemLp Ω f 2) (hdf : ∀ i, LocallyMemLp Ω (df i) 2) (h' : HasWeakGradientOn Ω g dg)
    (hg : LocallyMemLp Ω g 2) (hdg : ∀ i, LocallyMemLp Ω (dg i) 2) :
    HasWeakGradientOn Ω (fun x => B (f x) (g x)) fun i x =>
      B (f x) (dg i x) + B (df i x) (g x) := by
  intro η hη hs i
  obtain ⟨ζ, z1, z2, -, V, z3, z4, z5⟩ := exists_cutoff_eq_one hΩ hη.compact.isCompact hs
  obtain ⟨u, u1, u2, u3, -⟩ := (h.hasH1Gradient_smul hf hdf z1 z2).exists_smoothing
  obtain ⟨w, w1, w2, w3, -⟩ := (h'.hasH1Gradient_smul hg hdg z1 z2).exists_smoothing
  -- the product rule for the smooth functions
  have hk : ∀ k, ∫ x, partialDeriv i η x • B (u k x) (w k x) =
      -((∫ x, η x • B (u k x) (partialDeriv i (w k) x)) +
        ∫ x, η x • B (partialDeriv i (u k) x) (w k x)) := fun k => by
    have c1 : ContDiff ℝ ∞ fun x => B (u k x) (w k x) :=
      B.isBoundedBilinearMap.contDiff.comp ((u1 k).prodMk (w1 k))
    have c2 : ∀ x, partialDeriv i (fun x => B (u k x) (w k x)) x =
        B (u k x) (partialDeriv i (w k) x) + B (partialDeriv i (u k) x) (w k x) := fun x => by
      have := B.hasFDerivAt_of_bilinear ((u1 k).differentiable (by simp) x).hasFDerivAt
        ((w1 k).differentiable (by simp) x).hasFDerivAt
      rw [partialDeriv, this.fderiv]
      rfl
    have c3 : ∀ {v : R3 → F₃}, Continuous v → Integrable fun x => η x • v x := fun hv =>
      (hη.smooth.continuous.smul hv).integrable_of_hasCompactSupport hη.compact.smul_right
    have c4 : Continuous fun x => B (u k x) (partialDeriv i (w k) x) :=
      B.isBoundedBilinearMap.continuous.comp
        ((u1 k).continuous.prodMk (contDiff_partialDeriv (w1 k) i).continuous)
    have c5 : Continuous fun x => B (partialDeriv i (u k) x) (w k x) :=
      B.isBoundedBilinearMap.continuous.comp
        ((contDiff_partialDeriv (u1 k) i).continuous.prodMk (w1 k).continuous)
    rw [hasWeakGradient_of_contDiff c1 η hη i, ← integral_add (c3 c4) (c3 c5)]
    simp only [c2, smul_add]
  have l1 := u2.tendsto_integral_bilin B w2 (hη.partialDeriv i)
  have l2 := u2.tendsto_integral_bilin B (w3 i) hη
  have l3 := (u3 i).tendsto_integral_bilin B w2 hη
  have h1 := tendsto_nhds_unique (l1.congr hk) (l2.add l3).neg
  -- the cutoff is one on the support of `η`
  have z6 : ∀ x, η x ≠ 0 → ζ x = 1 ∧ partialDeriv i ζ x = 0 := fun x hx =>
    have hx' := z4 (subset_tsupport _ hx)
    ⟨z5 x hx', partialDeriv_eq_zero_of_eq_one z3 z5 hx' i⟩
  have z7 : ∀ x, partialDeriv i η x ≠ 0 → ζ x = 1 := fun x hx =>
    z5 x (z4 (tsupport_partialDeriv η i (subset_tsupport _ hx)))
  have e1 : ∀ x, partialDeriv i η x • B (ζ x • f x) (ζ x • g x) =
      partialDeriv i η x • B (f x) (g x) := fun x => by
    by_cases hx : partialDeriv i η x = 0
    · simp [hx]
    · simp [z7 x hx]
  have e2 : ∀ x, η x • B (ζ x • f x) (ζ x • dg i x + partialDeriv i ζ x • g x) =
      η x • B (f x) (dg i x) := fun x => by
    by_cases hx : η x = 0
    · simp [hx]
    · simp [z6 x hx]
  have e3 : ∀ x, η x • B (ζ x • df i x + partialDeriv i ζ x • f x) (ζ x • g x) =
      η x • B (df i x) (g x) := fun x => by
    by_cases hx : η x = 0
    · simp [hx]
    · simp [z6 x hx]
  simp only [e1, e2, e3] at h1
  have i1 := (hf.bilin (r := 1) B (hdg i)).integrable_smul le_rfl hη.smooth.continuous hη.compact hs
  have i2 := ((hdf i).bilin (r := 1) B hg).integrable_smul le_rfl hη.smooth.continuous hη.compact hs
  simp only [smul_add]
  rw [h1, integral_add i1 i2]

/-! ## The algebra -/

/-- Two functions that agree almost everywhere have the same weak gradients. -/
lemma HasWeakGradientOn.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : R3 → E}
    {g g' : Fin 3 → R3 → E} (h : HasWeakGradientOn Ω f g) (hf : f' =ᵐ[volume] f)
    (hg : ∀ i, g' i =ᵐ[volume] g i) : HasWeakGradientOn Ω f' g' := fun η hη hs i => by
  rw [integral_congr_ae (hf.mono fun x hx => congrArg (partialDeriv i η x • ·) hx), h η hη hs i,
    integral_congr_ae ((hg i).mono fun x hx => congrArg (η x • ·) hx)]

/-- The gradient vanishes outside the support. -/
lemma HasWeakGradientOn.gradient_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : R3 → E} {g : Fin 3 → R3 → E} (h : HasWeakGradientOn Set.univ f g)
    (hg : ∀ i, LocallyMemLp Set.univ (g i) 2) (i : Fin 3) :
    ∀ᵐ x, x ∉ tsupport f → g i x = 0 := by
  have h1 : LocallyIntegrable (g i) volume := locallyIntegrable_iff.2 fun K hK =>
    memLp_one_iff_integrable.1 ((hg i).mono_exponent one_le_two K (Set.subset_univ K) hK)
  exact ae_eq_zero_of_weak_partialDeriv (isClosed_tsupport f) h1
    (fun η hη => h η hη (Set.subset_univ _) i) fun x hx => image_eq_zero_of_notMem_tsupport hx

namespace IsLocalH1

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : R3 → E}
  {g g' : Fin 3 → R3 → E}

lemma congr (h : IsLocalH1 Ω f g) (hf : f' =ᵐ[volume] f) (hg : ∀ i, g' i =ᵐ[volume] g i) :
    IsLocalH1 Ω f' g' :=
  ⟨fun K hK hc => (h.bounded K hK hc).ae_eq (ae_restrict_of_ae hf.symm),
    fun i K hK hc => (h.gradient i K hK hc).ae_eq (ae_restrict_of_ae (hg i).symm),
    h.weak.congr hf hg⟩

lemma mono_set {Ω' : Set R3} (h : IsLocalH1 Ω f g) (hΩ : Ω' ⊆ Ω) : IsLocalH1 Ω' f g :=
  ⟨h.bounded.mono_set hΩ, fun i => (h.gradient i).mono_set hΩ,
    fun η hη hs i => h.weak η hη (hs.trans hΩ) i⟩

lemma of_hasH1Gradient (h : HasH1Gradient f g) (hf : LocallyMemLp Ω f ∞) : IsLocalH1 Ω f g :=
  ⟨hf, fun i => .of_memLp (h.memLp_gradient i), fun η hη _ i => h.weak η hη i⟩

lemma memLp_two (h : IsLocalH1 Ω f g) : LocallyMemLp Ω f 2 := h.bounded.mono_exponent le_top

lemma add (h : IsLocalH1 Ω f g) (h' : IsLocalH1 Ω f' g') :
    IsLocalH1 Ω (fun x => f x + f' x) fun i x => g i x + g' i x := by
  refine ⟨h.bounded.add h'.bounded, fun i => (h.gradient i).add (h'.gradient i),
    fun η hη hs i => ?_⟩
  have hd := hη.partialDeriv i
  have hds := (tsupport_partialDeriv η i).trans hs
  simp only [smul_add]
  rw [integral_add (h.memLp_two.integrable_smul one_le_two hd.smooth.continuous hd.compact hds)
    (h'.memLp_two.integrable_smul one_le_two hd.smooth.continuous hd.compact hds),
    integral_add ((h.gradient i).integrable_smul one_le_two hη.smooth.continuous hη.compact hs)
    ((h'.gradient i).integrable_smul one_le_two hη.smooth.continuous hη.compact hs),
    h.weak η hη hs i, h'.weak η hη hs i, neg_add]

lemma const_smul (h : IsLocalH1 Ω f g) (c : ℝ) :
    IsLocalH1 Ω (fun x => c • f x) fun i x => c • g i x := by
  refine ⟨fun K hK hc => (h.bounded K hK hc).const_smul c, fun i K hK hc =>
    (h.gradient i K hK hc).const_smul c, fun η hη hs i => ?_⟩
  simp only [smul_comm _ c]
  rw [integral_smul, integral_smul, h.weak η hη hs i, smul_neg]

lemma sub (h : IsLocalH1 Ω f g) (h' : IsLocalH1 Ω f' g') :
    IsLocalH1 Ω (fun x => f x - f' x) fun i x => g i x - g' i x := by
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using h.add (h'.const_smul (-1))

/-- The gradient vanishes outside the support. -/
lemma gradient_eq_zero [CompleteSpace E] (h : IsLocalH1 Set.univ f g) (i : Fin 3) :
    ∀ᵐ x, x ∉ tsupport f → g i x = 0 := h.weak.gradient_eq_zero h.gradient i

/-- A function has only one weak gradient. -/
lemma gradient_ae_eq [CompleteSpace E] (h : IsLocalH1 Set.univ f g) (h' : IsLocalH1 Set.univ f' g')
    (hf : f =ᵐ[volume] f') (i : Fin 3) : g i =ᵐ[volume] g' i := by
  have h1 : IsLocalH1 Set.univ (fun _ => (0 : E)) fun i x => g i x - g' i x :=
    (h.sub h').congr (hf.mono fun x hx => by simp [hx]) fun _ => .rfl
  filter_upwards [h1.gradient_eq_zero i] with x hx
  exact sub_eq_zero.1 (hx (by simp [tsupport, Function.support]))

/-- It is enough to know the function near every compact set. -/
lemma of_local (h : ∀ K ⊆ Ω, IsCompact K → ∃ f' g', IsLocalH1 Ω f' g' ∧
    (∀ᵐ x, x ∈ K → f x = f' x) ∧ ∀ i, ∀ᵐ x, x ∈ K → g i x = g' i x) : IsLocalH1 Ω f g := by
  refine ⟨fun K hK hc => ?_, fun i K hK hc => ?_, fun η hη hs i => ?_⟩
  · obtain ⟨f', g', h1, h2, -⟩ := h K hK hc
    exact (h1.bounded K hK hc).ae_eq ((ae_restrict_iff' hc.measurableSet).2
      (h2.mono fun x hx hx' => (hx hx').symm))
  · obtain ⟨f', g', h1, -, h2⟩ := h K hK hc
    exact (h1.gradient i K hK hc).ae_eq ((ae_restrict_iff' hc.measurableSet).2
      ((h2 i).mono fun x hx hx' => (hx hx').symm))
  · obtain ⟨f', g', h1, h2, h3⟩ := h _ hs hη.compact.isCompact
    refine (integral_congr_ae (h2.mono fun x hx => ?_)).trans ((h1.weak η hη hs i).trans
      (congrArg _ (integral_congr_ae ((h3 i).mono fun x hx => ?_))))
    · by_cases hx' : x ∈ tsupport η
      · simp only [hx hx']
      · have : partialDeriv i η x = 0 := partialDeriv_eq_zero_of_notMem_tsupport hx' i
        simp [this]
    · by_cases hx' : x ∈ tsupport η
      · simp only [hx hx']
      · simp [image_eq_zero_of_notMem_tsupport hx']

lemma memLp_top (h : IsLocalH1 Set.univ f g) (hc : HasCompactSupport f) : MemLp f ∞ volume := by
  have h1 := h.bounded _ (Set.subset_univ _) hc.isCompact
  rwa [← memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet.nullMeasurableSet,
    Set.indicator_eq_self.2 (subset_tsupport f)] at h1

/-- With compact support the function is in `H¹`. -/
lemma hasH1Gradient [CompleteSpace E] (h : IsLocalH1 Set.univ f g) (hc : HasCompactSupport f) :
    HasH1Gradient f g := by
  have hm := (isClosed_tsupport f).measurableSet.nullMeasurableSet (μ := (volume : Measure R3))
  refine ⟨?_, fun i => ?_, fun η hη i => h.weak η hη (Set.subset_univ _) i⟩
  · have h1 := h.memLp_two _ (Set.subset_univ _) hc.isCompact
    rwa [← memLp_indicator_iff_restrict hm, Set.indicator_eq_self.2 (subset_tsupport f)] at h1
  · have h1 := h.gradient i _ (Set.subset_univ _) hc.isCompact
    rw [← memLp_indicator_iff_restrict hm] at h1
    refine h1.ae_eq ((h.gradient_eq_zero i).mono fun x hx => ?_)
    by_cases hx' : x ∈ tsupport f
    · rw [Set.indicator_of_mem hx']
    · rw [Set.indicator_of_notMem hx', hx hx']

end Normed

lemma of_contDiff {f : R3 → F} (hf : ContDiff ℝ ∞ f) :
    IsLocalH1 Ω f fun i => partialDeriv i f :=
  ⟨.of_continuousOn hf.continuous.continuousOn, fun i =>
    .of_continuousOn (contDiff_partialDeriv hf i).continuous.continuousOn,
    fun η hη _ i => hasWeakGradient_of_contDiff hf η hη i⟩

lemma const (e : F) : IsLocalH1 Ω (fun _ => e) fun _ _ => 0 := by
  refine (of_contDiff (contDiff_const (c := e))).congr .rfl fun i => ae_of_all _ fun x => ?_
  simp only [partialDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply]

/-- **The product rule** for bilinear maps. -/
lemma bilin (hΩ : IsOpen Ω) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : R3 → F₁} {df : Fin 3 → R3 → F₁}
    {g : R3 → F₂} {dg : Fin 3 → R3 → F₂} (h : IsLocalH1 Ω f df) (h' : IsLocalH1 Ω g dg) :
    IsLocalH1 Ω (fun x => B (f x) (g x)) fun i x => B (f x) (dg i x) + B (df i x) (g x) :=
  ⟨h.bounded.bilin B h'.bounded,
    fun i => (h.bounded.bilin B (h'.gradient i)).add ((h.gradient i).bilin B h'.bounded),
    h.weak.bilin hΩ B h.memLp_two h.gradient h'.weak h'.memLp_two h'.gradient⟩

/-- The product rule for a real factor. -/
lemma smul (hΩ : IsOpen Ω) {a : R3 → ℝ} {da : Fin 3 → R3 → ℝ} {f : R3 → F} {df : Fin 3 → R3 → F}
    (h : IsLocalH1 Ω a da) (h' : IsLocalH1 Ω f df) :
    IsLocalH1 Ω (fun x => a x • f x) fun i x => a x • df i x + da i x • f x :=
  h.bilin hΩ (ContinuousLinearMap.lsmul ℝ ℝ) h'

lemma mul (hΩ : IsOpen Ω) {a b : R3 → ℝ} {da db : Fin 3 → R3 → ℝ} (h : IsLocalH1 Ω a da)
    (h' : IsLocalH1 Ω b db) :
    IsLocalH1 Ω (fun x => a x * b x) fun i x => a x * db i x + da i x * b x :=
  h.smul hΩ h'

/-- The product rule for the inner product. -/
lemma inner (hΩ : IsOpen Ω) {f g : R3 → F} {df dg : Fin 3 → R3 → F} (h : IsLocalH1 Ω f df)
    (h' : IsLocalH1 Ω g dg) :
    IsLocalH1 Ω (fun x => ⟪f x, g x⟫_ℝ) fun i x => ⟪f x, dg i x⟫_ℝ + ⟪df i x, g x⟫_ℝ :=
  h.bilin hΩ (innerSL ℝ) h'

lemma clm {f : R3 → F₁} {df : Fin 3 → R3 → F₁} (L : F₁ →L[ℝ] F₂) (h : IsLocalH1 Ω f df) :
    IsLocalH1 Ω (fun x => L (f x)) fun i x => L (df i x) := by
  refine ⟨fun K hK hc => L.comp_memLp' (h.bounded K hK hc), fun i K hK hc =>
    L.comp_memLp' (h.gradient i K hK hc), fun η hη hs i => ?_⟩
  have hd := hη.partialDeriv i
  have hds := (tsupport_partialDeriv η i).trans hs
  simp only [← map_smul]
  rw [L.integral_comp_comm (h.memLp_two.integrable_smul one_le_two hd.smooth.continuous
    hd.compact hds), L.integral_comp_comm ((h.gradient i).integrable_smul one_le_two
    hη.smooth.continuous hη.compact hs), h.weak η hη hs i, map_neg]

/-- **The chain rule** for a smooth function with bounded derivative. -/
lemma comp (hΩ : IsOpen Ω) {f : R3 → ℝ} {df : Fin 3 → R3 → ℝ} (h : IsLocalH1 Ω f df) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {C : ℝ} (hC : ∀ t, |Φ t| ≤ C) (hC' : ∀ t, |deriv Φ t| ≤ C) :
    IsLocalH1 Ω (fun x => Φ (f x)) fun i x => deriv Φ (f x) * df i x := by
  have hΦ' : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
  refine ⟨fun K hK hc => ?_, fun i K hK hc => ?_, fun η hη hs i => ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
    exact MemLp.of_bound (hΦ.continuous.comp_aestronglyMeasurable
      (h.bounded K hK hc).aestronglyMeasurable) C (ae_of_all _ fun x => hC _)
  · refine (h.gradient i K hK hc).of_le_mul (c := C) ((hΦ'.comp_aestronglyMeasurable
      (h.bounded K hK hc).aestronglyMeasurable).mul (h.gradient i K hK hc).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC' _) (norm_nonneg _)
  · obtain ⟨ζ, z1, z2, -, V, z3, z4, z5⟩ := exists_cutoff_eq_one hΩ hη.compact.isCompact hs
    have h1 := (h.weak.hasH1Gradient_smul h.memLp_two h.gradient z1 z2).weak_comp_deriv
      hΦ hC' η hη i
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h1.trans (congrArg _
      (integral_congr_ae (ae_of_all _ fun x => ?_))))
    · by_cases hx : partialDeriv i η x = 0
      · simp [hx]
      · simp [z5 x (z4 (tsupport_partialDeriv η i (subset_tsupport _ hx)))]
    · by_cases hx : η x = 0
      · simp [hx]
      · have hx' := z4 (subset_tsupport _ hx)
        simp [z5 x hx', partialDeriv_eq_zero_of_eq_one z3 z5 hx' i]

/-- The inverse of a function with positive lower bounds on compact sets. -/
lemma inv (hΩ : IsOpen Ω) {f : R3 → ℝ} {df : Fin 3 → R3 → ℝ} (h : IsLocalH1 Ω f df)
    (h0 : ∀ K ⊆ Ω, IsCompact K → ∃ δ > 0, ∀ᵐ x, x ∈ K → δ ≤ f x) :
    IsLocalH1 Ω (fun x => (f x)⁻¹) fun i x => -(f x ^ 2)⁻¹ * df i x :=
  of_local fun K hK hc => by
    obtain ⟨δ, hδ, h1⟩ := h0 K hK hc
    obtain ⟨Φ, C, h2, h3, h4, h5⟩ := exists_smooth_inv hδ
    exact ⟨_, _, h.comp hΩ h2 h3 h4, h1.mono fun x hx hx' => ((h5 _ (hx hx')).1).symm,
      fun i => h1.mono fun x hx hx' => by rw [(h5 _ (hx hx')).2]⟩

end IsLocalH1

end MolecularGround
