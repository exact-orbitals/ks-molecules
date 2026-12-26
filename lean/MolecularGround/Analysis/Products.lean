module

public import MolecularGround.Analysis.Hardy

/-!
# Products with smooth functions in `H¹` and `H²`

The product of a function in `H¹` or `H²` with a smooth function `a` has the weak derivatives
`∂ᵢ(a f) = a ∂ᵢf + ∂ᵢa f` and `Δ(a f) = a Δf + 2 ∇a · ∇f + Δa f`, if these are in `L²`. This holds
if `f` or `a` has compact support.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace

public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F} {l : EuclideanSpace ℝ ι → F}
  {a : EuclideanSpace ℝ ι → ℝ}

/-- `Δ(a b) = a Δb + 2 ∇a · ∇b + Δa b`. -/
lemma laplacian_smul_eq {b : EuclideanSpace ℝ ι → F} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (x : EuclideanSpace ℝ ι) :
    Δ (fun y => a y • b y) x =
      a x • Δ b x + (2 : ℝ) • ∑ i, partialDeriv i a x • partialDeriv i b x + Δ a x • b x := by
  have hd : ∀ {c : EuclideanSpace ℝ ι → F}, ContDiff ℝ ∞ c → Differentiable ℝ c :=
    fun h => h.differentiable (by simp)
  have hd' : ∀ {c : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ c → Differentiable ℝ c :=
    fun h => h.differentiable (by simp)
  have hab : ContDiff ℝ ∞ fun y => a y • b y := ha.smul hb
  rw [laplacian_eq_sum_partialDeriv hab, laplacian_eq_sum_partialDeriv ha,
    laplacian_eq_sum_partialDeriv hb, Finset.smul_sum, Finset.smul_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv i (fun y => a y • b y) =
      fun y => a y • partialDeriv i b y + partialDeriv i a y • b y :=
    funext fun y => partialDeriv_smul (hd' ha y) (hd hb y) i
  have ha' := contDiff_partialDeriv ha i
  have hb' := contDiff_partialDeriv hb i
  rw [h1, partialDeriv_add (f := fun y => a y • partialDeriv i b y)
      (g := fun y => partialDeriv i a y • b y) (hd (ha.smul hb') x) (hd (ha'.smul hb) x),
    partialDeriv_smul (hd' ha x) (hd hb' x), partialDeriv_smul (hd' ha' x) (hd hb x), two_smul]
  abel

/-- The gradient of a smooth function is its weak gradient. -/
lemma hasWeakGradient_of_contDiff [CompleteSpace F] (hf : ContDiff ℝ ∞ f) :
    HasWeakGradient f fun i => partialDeriv i f := by
  intro η hη i
  have hc : ∀ {α : EuclideanSpace ℝ ι → ℝ} {β : EuclideanSpace ℝ ι → F}, IsTest α → Continuous β →
      Integrable fun x => α x • β x := fun hα hβ =>
    (hα.smooth.continuous.smul hβ).integrable_of_hasCompactSupport hα.compact.smul_right
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (v := EuclideanSpace.single i 1) (f := η) (g := f)
    (f' := partialDeriv i η) (g' := partialDeriv i f) (μ := volume)
    (hc (hη.partialDeriv i) hf.continuous) (hc hη (contDiff_partialDeriv hf i).continuous)
    (hc hη hf.continuous)
    (fun x _ => (hη.smooth.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
    (fun x _ => (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
  simp only [ContinuousLinearMap.lsmul_apply] at h
  rw [h, neg_neg]

lemma IsTest.hasH1Gradient [CompleteSpace F] (hf : IsTest f) :
    HasH1Gradient f fun i => partialDeriv i f where
  memLp := hf.memLp
  memLp_gradient i :=
    (hf.partialDeriv i).memLp
  weak := hasWeakGradient_of_contDiff hf.smooth

/-- The product rule for weak gradients. -/
lemma HasWeakGradient.smul (h : HasWeakGradient f g) (hf : LocallyIntegrable f volume)
    (hg : ∀ i, LocallyIntegrable (g i) volume) (ha : ContDiff ℝ ∞ a) :
    HasWeakGradient (fun x => a x • f x) fun i x => a x • g i x + partialDeriv i a x • f x := by
  have ha' := fun i => (contDiff_partialDeriv ha i).continuous
  intro η hη i
  have hηa : IsTest fun x => η x * a x := ⟨hη.smooth.mul ha, hη.compact.mul_right⟩
  have hw := h _ hηa i
  have hp : ∀ x, partialDeriv i (fun x => η x * a x) x =
      η x * partialDeriv i a x + partialDeriv i η x * a x := fun x =>
    partialDeriv_smul (hη.smooth.differentiable (by simp) x) (ha.differentiable (by simp) x) i
  have i1 : Integrable fun x => (η x * partialDeriv i a x) • f x :=
    hf.integrable_smul_left_of_hasCompactSupport (hη.smooth.continuous.mul (ha' i))
      hη.compact.mul_right
  have i2 : Integrable fun x => (partialDeriv i η x * a x) • f x :=
    hf.integrable_smul_left_of_hasCompactSupport
      ((hη.partialDeriv i).smooth.continuous.mul ha.continuous)
      (hη.partialDeriv i).compact.mul_right
  have i3 : Integrable fun x => (η x * a x) • g i x :=
    (hg i).integrable_smul_left_of_hasCompactSupport (hη.smooth.continuous.mul ha.continuous)
      hη.compact.mul_right
  simp only [hp, add_smul] at hw
  rw [integral_add i1 i2] at hw
  simp only [smul_add, smul_smul]
  rw [integral_add i3 i1, neg_add, ← hw]
  abel

lemma HasH1Gradient.weak_smul (h : HasH1Gradient f g) (ha : ContDiff ℝ ∞ a) :
    HasWeakGradient (fun x => a x • f x) fun i x => a x • g i x + partialDeriv i a x • f x :=
  h.weak.smul (h.memLp.locallyIntegrable (by norm_num))
    (fun i => (h.memLp_gradient i).locallyIntegrable (by norm_num)) ha

/-- Localizing a distributional Laplacian by a smooth multiplier. The equation is needed
only for tests whose support is contained in the support of the multiplier. -/
lemma HasH1Gradient.smul_local_laplacian_of_memLp (hH : HasH1Gradient f g)
    (hl : MemLp l 2 volume)
    (hweak : ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → tsupport η ⊆ tsupport a →
      ∫ x, Δ η x • f x = ∫ x, η x • l x) (ha : ContDiff ℝ ∞ a)
    (h0 : MemLp (fun x => a x • f x) 2 volume)
    (h1 : ∀ i, MemLp (fun x => a x • g i x + partialDeriv i a x • f x) 2 volume)
    (h2 : MemLp (fun x => a x • l x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • f x)
      2 volume) :
    HasH2Laplacian (fun x => a x • f x) (fun i x => a x • g i x + partialDeriv i a x • f x)
      fun x => a x • l x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • f x := by
  have ha' := fun i => contDiff_partialDeriv ha i
  refine ⟨⟨h0, h1, hH.weak_smul ha⟩, h2, fun η hη => ?_⟩
  have hηa : IsTest fun x => a x * η x := hη.smul ha
  have hw := hweak _ hηa tsupport_mul_subset_left
  -- The weak gradient of `∂ᵢa f`.
  have hg : ∀ i, ∫ x, partialDeriv i η x • (partialDeriv i a x • f x) =
      -∫ x, η x • (partialDeriv i a x • g i x + partialDeriv i (partialDeriv i a) x • f x) :=
    fun i => hH.weak_smul (ha' i) η hη i
  have hint : ∀ {b : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → F}, Continuous b →
      HasCompactSupport b → MemLp v 2 volume → Integrable fun x => b x • v x := fun hb hbc hv =>
    (hv.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hb hbc
  have hηc := hη.smooth.continuous
  have hη2 : IsTest (Δ η) := hη.laplacian
  have i1 : Integrable fun x => (a x * Δ η x) • f x :=
    hint (ha.continuous.mul hη2.smooth.continuous) hη2.compact.mul_left hH.memLp
  have i2 : ∀ i, Integrable fun x => (partialDeriv i a x * partialDeriv i η x) • f x := fun i =>
    hint ((ha' i).continuous.mul (hη.partialDeriv i).smooth.continuous)
      (hη.partialDeriv i).compact.mul_left hH.memLp
  have i3 : Integrable fun x => (Δ a x * η x) • f x :=
    hint ((contDiff_laplacian ha).continuous.mul hηc) hη.compact.mul_left hH.memLp
  have i4 : Integrable fun x => (a x * η x) • l x :=
    hint (ha.continuous.mul hηc) hη.compact.mul_left hl
  have i5 : ∀ i, Integrable fun x => (partialDeriv i a x * η x) • g i x := fun i =>
    hint ((ha' i).continuous.mul hηc) hη.compact.mul_left (hH.memLp_gradient i)
  have i6 : ∀ i, Integrable fun x => (partialDeriv i (partialDeriv i a) x * η x) • f x := fun i =>
    hint ((contDiff_partialDeriv (ha' i) i).continuous.mul hηc) hη.compact.mul_left hH.memLp
  have e1 : ∀ x, Δ (fun x => a x * η x) x • f x = (a x * Δ η x) • f x +
      (2 : ℝ) • ∑ i, (partialDeriv i a x * partialDeriv i η x) • f x + (Δ a x * η x) • f x := by
    intro x
    have h1 := laplacian_smul_eq ha hη.smooth x
    simp only [smul_eq_mul] at h1
    rw [h1, add_smul, add_smul, mul_smul (2 : ℝ), Finset.sum_smul]
  have e2 : ∀ x, η x • (a x • l x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • f x) =
      (a x * η x) • l x + (2 : ℝ) • ∑ i, (partialDeriv i a x * η x) • g i x +
        (Δ a x * η x) • f x := by
    intro x
    rw [smul_add, smul_add, smul_comm (η x) (2 : ℝ), Finset.smul_sum]
    simp only [smul_smul, mul_comm (η x)]
  have e3 : ∀ i, ∫ x, (partialDeriv i a x * partialDeriv i η x) • f x =
      -((∫ x, (partialDeriv i a x * η x) • g i x) +
        ∫ x, (partialDeriv i (partialDeriv i a) x * η x) • f x) := by
    intro i
    rw [← integral_add (i5 i) (i6 i)]
    have h1 := hg i
    simp only [smul_add, smul_smul] at h1
    simpa only [mul_comm] using h1
  have e4 : ∑ i, ∫ x, (partialDeriv i (partialDeriv i a) x * η x) • f x =
      ∫ x, (Δ a x * η x) • f x := by
    rw [← integral_finsetSum _ fun i _ => i6 i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [laplacian_eq_sum_partialDeriv ha x, Finset.sum_mul, Finset.sum_smul]
  have i2s : Integrable fun x => (2 : ℝ) • ∑ i, (partialDeriv i a x * partialDeriv i η x) • f x :=
    (integrable_finsetSum _ fun i _ => i2 i).smul (2 : ℝ)
  have i5s : Integrable fun x => (2 : ℝ) • ∑ i, (partialDeriv i a x * η x) • g i x :=
    (integrable_finsetSum _ fun i _ => i5 i).smul (2 : ℝ)
  have i12 : Integrable fun x => (a x * Δ η x) • f x +
      (2 : ℝ) • ∑ i, (partialDeriv i a x * partialDeriv i η x) • f x := i1.add i2s
  have i45 : Integrable fun x => (a x * η x) • l x +
      (2 : ℝ) • ∑ i, (partialDeriv i a x * η x) • g i x := i4.add i5s
  simp only [e1] at hw
  rw [integral_add i12 i3, integral_add i1 i2s, integral_smul,
    integral_finsetSum _ fun i _ => i2 i] at hw
  simp only [e3, Finset.sum_neg_distrib, Finset.sum_add_distrib, e4] at hw
  simp only [e2]
  rw [integral_add i45 i3, integral_add i4 i5s, integral_smul,
    integral_finsetSum _ fun i _ => i5 i]
  have e5 : ∀ x, Δ η x • a x • f x = (a x * Δ η x) • f x := fun x => by rw [smul_smul, mul_comm]
  simp only [e5]
  have hw' := eq_sub_of_add_eq (eq_sub_of_add_eq hw)
  rw [hw']
  module

/-- The product rule in `H²`, for products in `L²`. -/
lemma HasH2Laplacian.smul_of_memLp (h : HasH2Laplacian f g l) (ha : ContDiff ℝ ∞ a)
    (h0 : MemLp (fun x => a x • f x) 2 volume)
    (h1 : ∀ i, MemLp (fun x => a x • g i x + partialDeriv i a x • f x) 2 volume)
    (h2 : MemLp (fun x => a x • l x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • f x)
      2 volume) :
    HasH2Laplacian (fun x => a x • f x) (fun i x => a x • g i x + partialDeriv i a x • f x)
      fun x => a x • l x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • f x :=
  h.hasH1Gradient.smul_local_laplacian_of_memLp h.memLp_laplacian
    (fun η hη _ => h.weak η hη) ha h0 h1 h2

section Compact

variable [CompleteSpace F] (hc : HasCompactSupport f)

include hc

/-- A function in `H¹` with compact support, its gradient and its Laplacian vanish outside a compact
set, and smooth functions approximate them. -/
lemma HasH1Gradient.exists_smoothing_compact (h : HasH1Gradient f g) :
    ∃ K, IsCompact K ∧ ∃ u : ℕ → EuclideanSpace ℝ ι → F, (∀ k, IsTest (u k)) ∧ L2Limit K u f ∧
      (∀ i, L2Limit K (fun k => partialDeriv i (u k)) (g i)) ∧
      ∀ l, HasH2Laplacian f g l → L2Limit K (fun k => Δ (u k)) l := by
  obtain ⟨u, h1, h2, h3, h4, -⟩ := h.exists_smoothing
  have hK : IsCompact (Metric.cthickening 1 (tsupport f)) := hc.isCompact.cthickening
  exact ⟨_, hK, u, fun k => ⟨h1 k, HasCompactSupport.intro hK (h2.eq_zero k)⟩, h2, h3, h4⟩

/-- Integration by parts against `|f|²` for compact support. -/
lemma HasH1Gradient.integral_partialDeriv_mul_sq_compact (h : HasH1Gradient f g)
    (ha : ContDiff ℝ ∞ a) (i : ι) :
    ∫ x, partialDeriv i a x * ‖f x‖ ^ 2 = -(2 * ∫ x, a x * ⟪g i x, f x⟫_ℝ) := by
  have hK : IsCompact (Metric.cthickening 1 (tsupport f)) := hc.isCompact.cthickening
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuous.continuousOn
  obtain ⟨C', hC'⟩ :=
    hK.exists_bound_of_continuousOn (contDiff_partialDeriv ha i).continuous.continuousOn
  exact h.integral_partialDeriv_mul_sq ha i (C := max C C')
    fun x hx => ⟨(hC x hx).trans (le_max_left _ _), (hC' x hx).trans (le_max_right _ _)⟩

/-- The product rule in `H¹` for compact support. -/
lemma HasH1Gradient.smul (h : HasH1Gradient f g) (ha : ContDiff ℝ ∞ a) :
    HasH1Gradient (fun x => a x • f x) fun i x => a x • g i x + partialDeriv i a x • f x := by
  obtain ⟨K, hK, u, -, h0, h1, -⟩ := h.exists_smoothing_compact hc
  have ha' := fun i => (contDiff_partialDeriv ha i).continuous
  exact ⟨(h0.smul_continuous hK ha.continuous).memLp_limit, fun i =>
    (((h1 i).smul_continuous hK ha.continuous).add (h0.smul_continuous hK (ha' i))).memLp_limit,
    h.weak_smul ha⟩

/-- The product rule in `H²` for compact support. -/
lemma HasH2Laplacian.smul (h : HasH2Laplacian f g l) (ha : ContDiff ℝ ∞ a) :
    HasH2Laplacian (fun x => a x • f x) (fun i x => a x • g i x + partialDeriv i a x • f x)
      fun x => a x • l x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • f x := by
  have hH := h.hasH1Gradient
  obtain ⟨K, hK, u, -, h0, h1, h2⟩ := hH.exists_smoothing_compact hc
  have ha' := fun i => contDiff_partialDeriv ha i
  have hsum := L2Limit.sum (s := Finset.univ) fun i _ =>
    (h1 i).smul_continuous hK (ha' i).continuous
  have hH1 := hH.smul hc ha
  exact h.smul_of_memLp ha hH1.memLp hH1.memLp_gradient
    ((((h2 l h).smul_continuous hK ha.continuous).add
      (hsum.smul_continuous hK (continuous_const (y := (2 : ℝ))))).add
        (h0.smul_continuous hK (contDiff_laplacian ha).continuous)).memLp_limit

end Compact

end MolecularGround
