module

public import MolecularGround.Analysis.Cutoffs
public import MolecularGround.Analysis.Energy
public import MolecularGround.Analysis.StateSpace
public import MolecularGround.Analysis.Limits

/-!
# Local weak elliptic equations

These lemmas apply to arbitrary finite-dimensional real Euclidean spaces and Hilbert-valued
solutions. All cutoffs are explicit, and only the distributional equation on their support is used.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]
  {u l : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F}
  {Ω : Set (EuclideanSpace ℝ ι)}

/-- A distributional equation on an open region (tests are globally compact and supported there). -/
def HasWeakLaplacianIn (Ω : Set (EuclideanSpace ℝ ι)) (u l : EuclideanSpace ℝ ι → F) : Prop :=
  ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → tsupport η ⊆ Ω →
    ∫ x, Δ η x • u x = ∫ x, η x • l x

/-- The equation is insensitive to changing either side outside its region. -/
lemma HasWeakLaplacianIn.congr_on {u' l' : EuclideanSpace ℝ ι → F}
    (hw : HasWeakLaplacianIn Ω u l)
    (hu' : Set.EqOn u' u Ω) (hl' : Set.EqOn l' l Ω) : HasWeakLaplacianIn Ω u' l' := by
  intro η hη hs
  have h1 : (∫ x, Δ η x • u' x) = ∫ x, Δ η x • u x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change Δ η x • u' x = Δ η x • u x
    by_cases hx : x ∈ tsupport η
    · rw [hu' (hs hx)]
    · rw [laplacian_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  have h2 : (∫ x, η x • l' x) = ∫ x, η x • l x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change η x • l' x = η x • l x
    by_cases hx : x ∈ tsupport η
    · rw [hl' (hs hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [h1,h2,hw η hη hs]

/-- A compact real multiplier of an L² function is again L². -/
lemma IsTest.memLp_smul_two {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a)
    (hf : MemLp u 2 volume) : MemLp (fun x => a x • u x) 2 volume :=
  memLp_smul_of_compact ha.smooth.continuous ha.compact hf

/-- Local H² recovery from an H¹ function and an L² distributional Laplacian. -/
lemma HasH1Gradient.cutoff_laplacian (h : HasH1Gradient u g) (hl : MemLp l 2 volume)
    (hw : HasWeakLaplacianIn Ω u l) {a : EuclideanSpace ℝ ι → ℝ}
    (ha : IsTest a) (hΩ : tsupport a ⊆ Ω) :
    HasH2Laplacian (fun x => a x • u x) (mulGradient a u g)
      (fun x => a x • l x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • u x) := by
  refine h.smul_local_laplacian_of_memLp hl (fun η hη hs => hw η hη (hs.trans hΩ))
    ha.smooth (ha.memLp_smul_two h.memLp) (fun i => ?_) ?_
  · exact (ha.memLp_smul_two (h.memLp_gradient i)).add ((ha.partialDeriv i).memLp_smul_two h.memLp)
  · exact ((ha.memLp_smul_two hl).add
      ((memLp_finsetSum Finset.univ fun i _ =>
        (ha.partialDeriv i).memLp_smul_two (h.memLp_gradient i)).const_smul (2 : ℝ))).add
        (ha.laplacian.memLp_smul_two h.memLp)

/-- Compact smooth functions and their first derivatives are globally bounded. -/
lemma IsTest.isBoundedSmooth_of_compact {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a) :
    IsBoundedSmooth a := by
  obtain ⟨C,hC⟩ := ha.compact.exists_bound_of_continuous ha.smooth.continuous
  choose B hB using fun i => (ha.partialDeriv i).compact.exists_bound_of_continuous
    (ha.partialDeriv i).smooth.continuous
  refine ⟨ha.smooth, ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩,
    ⟨∑ i, max (B i) 0, fun i x => ?_⟩⟩
  exact (by simpa [Real.norm_eq_abs] using hB i x : |partialDeriv i a x| ≤ B i).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (fun j _ => le_max_right (B j) 0) (Finset.mem_univ i)))

/-- Local energy identity for compact weights. The second cutoff is one near the support of
the first, so the global H² integration by parts lemma applies without any boundary terms. -/
lemma HasH1Gradient.local_energy_identity (h : HasH1Gradient u g) (hl : MemLp l 2 volume)
    (hw : HasWeakLaplacianIn Ω u l) (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a) (has : tsupport a ⊆ Ω) :
    ∑ i, ∫ x, ‖mulGradient a u g i x‖ ^ 2 =
      (∑ i, ∫ x, ‖partialDeriv i a x • u x‖ ^ 2) - ∫ x, ⟪a x • l x, a x • u x⟫_ℝ := by
  obtain ⟨b,hb,hbs,-,V,hV,hsub,hb1⟩ :=
    exists_cutoff_eq_one hΩ ha.compact.isCompact has
  have hcut := h.cutoff_laplacian hl hw hb hbs
  have hE : ∑ i, ∫ x, ‖mulGradient a (fun x => b x • u x) (mulGradient b u g) i x‖ ^ 2 =
      (∑ i, ∫ x, ‖partialDeriv i a x • b x • u x‖ ^ 2) -
        ∫ x, ⟪a x • (b x • l x + (2 : ℝ) • ∑ i, partialDeriv i b x • g i x + Δ b x • u x),
          a x • b x • u x⟫_ℝ := by
    have hh := hcut.sum_integral_sq_smul ha
    change (∑ i, ∫ x, ‖mulGradient a (fun x => b x • u x) (mulGradient b u g) i x‖ ^ 2) = _ at hh
    rw [hh]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards with x
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    · apply integral_congr_ae
      filter_upwards with x
      simp only [real_inner_smul_left,real_inner_smul_right]
      ring
  have h1 (i : ι) (x : EuclideanSpace ℝ ι) :
      mulGradient a (fun x => b x • u x) (mulGradient b u g) i x = mulGradient a u g i x := by
    by_cases hx : x ∈ tsupport a
    · simp [mulGradient,hb1 x (hsub hx),partialDeriv_eq_zero_of_eq_one hV hb1 (hsub hx) i]
    · have ha0 := image_eq_zero_of_notMem_tsupport hx
      have ha' := partialDeriv_eq_zero_of_notMem_tsupport hx i
      simp [mulGradient,ha0,ha']
  have h2 (i : ι) (x : EuclideanSpace ℝ ι) :
      partialDeriv i a x • b x • u x = partialDeriv i a x • u x := by
    by_cases hx : x ∈ tsupport a
    · simp [hb1 x (hsub hx)]
    · rw [partialDeriv_eq_zero_of_notMem_tsupport hx i, zero_smul, zero_smul]
  have h3 (x : EuclideanSpace ℝ ι) : a x • b x • u x = a x • u x := by
    by_cases hx : x ∈ tsupport a
    · simp [hb1 x (hsub hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h4 (x : EuclideanSpace ℝ ι) :
      a x • (b x • l x + (2 : ℝ) • ∑ i, partialDeriv i b x • g i x + Δ b x • u x) =
      a x • l x := by
    by_cases hx : x ∈ tsupport a
    · simp [hb1 x (hsub hx),partialDeriv_eq_zero_of_eq_one hV hb1 (hsub hx),
        laplacian_eq_zero_of_eq_one hV hb1 (hsub hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simpa only [h1,h2,h3,h4] using hE

/-- One Caccioppoli estimate for a local weak solution with an arbitrary L² source. The norm
of the gradient of the cutoff solution is controlled by the source, not any derivative of it. -/
lemma HasH1Gradient.local_caccioppoli (h : HasH1Gradient u g) (hl : MemLp l 2 volume)
    (hw : HasWeakLaplacianIn Ω u l) (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a) (has : tsupport a ⊆ Ω)
    {A : ℝ} (hA : ∀ x, ∑ i, partialDeriv i a x ^ 2 ≤ A ^ 2)
    (ha1 : ∀ x, |a x| ≤ 1) :
    ∑ i, ∫ x, ‖mulGradient a u g i x‖ ^ 2 ≤
      (A ^ 2 + 1 / 2) * (∫ x in Ω, ‖u x‖ ^ 2) + (1 / 2) * ∫ x in Ω, ‖l x‖ ^ 2 := by
  have hE := h.local_energy_identity hl hw hΩ ha has
  have hbs := ha.isBoundedSmooth_of_compact
  have hgrad : ∀ i, Integrable (fun x => ‖partialDeriv i a x • u x‖ ^ 2) :=
    fun i => (hbs.memLp_deriv h.memLp i).integrable_norm_pow two_ne_zero
  have hiu := h.memLp.integrable_norm_pow two_ne_zero
  have hil := hl.integrable_norm_pow two_ne_zero
  have hD : (∑ i, ∫ x, ‖partialDeriv i a x • u x‖ ^ 2) ≤
      A ^ 2 * ∫ x in Ω, ‖u x‖ ^ 2 := by
    rw [← integral_finsetSum _ (fun i _ => hgrad i),← integral_const_mul,
      ← integral_indicator hΩ.measurableSet]
    refine integral_mono (integrable_finsetSum _ (fun i _ => hgrad i))
      ((hiu.const_mul _).indicator hΩ.measurableSet) fun x => ?_
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hA x) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hx]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i _
      rw [partialDeriv_eq_zero_of_notMem_tsupport (fun hxs => hx (has hxs)) i,
        zero_smul,norm_zero,zero_pow two_ne_zero]
  have hS : -(∫ x, ⟪a x • l x, a x • u x⟫_ℝ) ≤
      (1 / 2) * (∫ x in Ω, ‖u x‖ ^ 2) + (1 / 2) * ∫ x in Ω, ‖l x‖ ^ 2 := by
    rw [← integral_neg,← integral_const_mul,← integral_const_mul,
      ← integral_add (hiu.const_mul _).integrableOn (hil.const_mul _).integrableOn,
      ← integral_indicator hΩ.measurableSet]
    refine integral_mono (integrable_inner_of_memLp (hbs.memLp hl) (hbs.memLp h.memLp)).neg
      (((hiu.const_mul _).add (hil.const_mul _)).indicator hΩ.measurableSet) fun x => ?_
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
      have hN : ‖a x • l x‖ ≤ ‖l x‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha1 x)
      have hN' : ‖a x • u x‖ ≤ ‖u x‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha1 x)
      have hI : -⟪a x • l x, a x • u x⟫_ℝ ≤ ‖l x‖ * ‖u x‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hN hN' (norm_nonneg _) (norm_nonneg _)))
      nlinarith [sq_nonneg (‖l x‖ - ‖u x‖)]
    · rw [Set.indicator_of_notMem hx]
      have ha0 : a x = 0 := image_eq_zero_of_notMem_tsupport (fun hxs => hx (has hxs))
      simp [ha0]
  rw [hE]
  linarith

/-- The distributional Laplacian of a smooth compactly supported function is its classical
Laplacian. -/
lemma IsTest.hasH2Laplacian_of_compact {v : EuclideanSpace ℝ ι → F} (hv : IsTest v) :
    HasH2Laplacian v (fun i => partialDeriv i v) (Δ v) := by
  refine ⟨hv.hasH1Gradient, hv.laplacian.memLp, fun η hη => ?_⟩
  have h1 (i : ι) := (hv.hasH1Gradient.weak _ (hη.partialDeriv i) i)
  have h2 (i : ι) := ((hv.partialDeriv i).hasH1Gradient.weak _ hη i)
  have h3 (i : ι) : ∫ x, partialDeriv i (partialDeriv i η) x • v x =
      ∫ x, η x • partialDeriv i (partialDeriv i v) x := by
    rw [h1 i,h2 i,neg_neg]
  simp only [laplacian_eq_sum_partialDeriv hη.smooth,laplacian_eq_sum_partialDeriv hv.smooth,
    Finset.sum_smul,Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => L2Limit.integrable_smul
    ((hη.partialDeriv i).partialDeriv i).memLp hv.hasH1Gradient.memLp,
    integral_finsetSum _ fun i _ => L2Limit.integrable_smul hη.memLp
      ((hv.partialDeriv i).partialDeriv i).hasH1Gradient.memLp]
  exact Finset.sum_congr rfl fun i _ => h3 i

end MolecularGround
