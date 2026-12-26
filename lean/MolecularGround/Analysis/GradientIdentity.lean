module

public import MolecularGround.Analysis.SecondOrder

/-!
# The gradient of a function in `H²` against a weight

For a smooth weight `G ≥ 0` with bounded derivatives and `f` in `H²`,
`-½ ∫ ΔG |∇f|² + ∫ G |D²f|² = ∫ G |Δf|² + ∫ ⟨Δf, ∇G · ∇f⟩`. No third derivative of `f` appears. We
use the inequality without the second integral (`TestLimit.integral_laplacian_mul_gradient_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {G : EuclideanSpace ℝ ι → ℝ}

/-- Integration by parts for test functions. -/
lemma IsTest.integral_inner_partialDeriv {v w : EuclideanSpace ℝ ι → F} (hv : IsTest v)
    (hw : IsTest w) (i : ι) :
    ∫ x, ⟪v x, partialDeriv i w x⟫_ℝ = -∫ x, ⟪partialDeriv i v x, w x⟫_ℝ :=
  MolecularGround.integral_inner_partialDeriv (hv.smooth.differentiable (by simp))
    (hw.smooth.differentiable (by simp)) i
    (integrable_inner_of_memLp (hv.partialDeriv i).memLp hw.memLp)
    (integrable_inner_of_memLp hv.memLp (hw.partialDeriv i).memLp)
    (integrable_inner_of_memLp hv.memLp hw.memLp)

/-- `∫ ∂ₖG ⟨∂ₖv, v⟩ = -½ ∫ ∂ₖ∂ₖG |v|²`. -/
private lemma integral_deriv_mul_inner (hG : ContDiff ℝ ∞ G) {v : EuclideanSpace ℝ ι → F}
    (hv : IsTest v) (k : ι) :
    2 * ∫ x, ⟪partialDeriv k G x • v x, partialDeriv k v x⟫_ℝ =
      -∫ x, ⟪partialDeriv k (partialDeriv k G) x • v x, v x⟫_ℝ := by
  have hG' := contDiff_partialDeriv hG k
  have h1 : IsTest fun x => partialDeriv k G x • v x := hv.smul hG'
  have h2 := h1.integral_inner_partialDeriv hv k
  have h3 : ∀ x, ⟪partialDeriv k (fun x => partialDeriv k G x • v x) x, v x⟫_ℝ =
      ⟪partialDeriv k G x • v x, partialDeriv k v x⟫_ℝ +
        ⟪partialDeriv k (partialDeriv k G) x • v x, v x⟫_ℝ := by
    intro x
    rw [partialDeriv_smul (hG'.differentiable (by simp) x) (hv.smooth.differentiable (by simp) x),
      inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      real_inner_comm (v x) (partialDeriv k v x)]
  simp only [h3] at h2
  rw [integral_add (integrable_inner_of_memLp h1.memLp (hv.partialDeriv k).memLp)
    (integrable_inner_of_memLp (hv.smul (contDiff_partialDeriv hG' k)).memLp hv.memLp)]
    at h2
  linarith

/-- The inequality for test functions. -/
private lemma IsTest.integral_gradient_le (hG : ContDiff ℝ ∞ G) (hG0 : ∀ x, 0 ≤ G x)
    {w : EuclideanSpace ℝ ι → F} (hw : IsTest w) :
    -∑ i, ∑ k, ∫ x, ⟪partialDeriv k (partialDeriv k G) x • partialDeriv i w x,
        partialDeriv i w x⟫_ℝ ≤
      2 * (∫ x, ⟪G x • Δ w x, Δ w x⟫_ℝ) +
        2 * ∑ i, ∫ x, ⟪partialDeriv i G x • partialDeriv i w x, Δ w x⟫_ℝ := by
  have h1 := fun i => hw.partialDeriv i
  have h2 := fun i k => (h1 i).partialDeriv k
  have hGw : ∀ i, IsTest fun x => G x • partialDeriv i w x := fun i => (h1 i).smul hG
  have d1 : ∀ i k x, partialDeriv k (fun x => G x • partialDeriv i w x) x =
      G x • partialDeriv k (partialDeriv i w) x + partialDeriv k G x • partialDeriv i w x :=
    fun i k x => partialDeriv_smul (hG.differentiable (by simp) x)
      ((h1 i).smooth.differentiable (by simp) x) k
  have hΔ : ∀ x, Δ w x = ∑ i, partialDeriv i (partialDeriv i w) x :=
    laplacian_eq_sum_partialDeriv hw.smooth
  have mG : ∀ i k, MemLp (fun x => G x • partialDeriv k (partialDeriv i w) x) 2 volume :=
    fun i k => ((h2 i k).smul hG).memLp
  have mG' : ∀ i k, MemLp (fun x => partialDeriv k G x • partialDeriv i w x) 2 volume :=
    fun i k => ((h1 i).smul (contDiff_partialDeriv hG k)).memLp
  have mΔ : MemLp (Δ w) 2 volume := hw.laplacian.memLp
  -- The sum of `∫ ⟨Δw, ∂ᵢ(G ∂ᵢw)⟩`, computed in two ways.
  have s1 : ∑ i, ∫ x, ⟪partialDeriv i (fun x => G x • partialDeriv i w x) x, Δ w x⟫_ℝ =
      (∫ x, ⟪G x • Δ w x, Δ w x⟫_ℝ) +
        ∑ i, ∫ x, ⟪partialDeriv i G x • partialDeriv i w x, Δ w x⟫_ℝ := by
    simp only [d1, inner_add_left]
    rw [Finset.sum_congr rfl fun i _ => integral_add
      (integrable_inner_of_memLp (mG i i) mΔ) (integrable_inner_of_memLp (mG' i i) mΔ),
      Finset.sum_add_distrib, ← integral_finsetSum _ fun i _ =>
        integrable_inner_of_memLp (mG i i) mΔ]
    congr 2
    funext x
    rw [← sum_inner, ← Finset.smul_sum, ← hΔ]
  have s2 : ∀ i k, ∫ x, ⟪partialDeriv i (fun x => G x • partialDeriv i w x) x,
      partialDeriv k (partialDeriv k w) x⟫_ℝ =
      (∫ x, ⟪G x • partialDeriv k (partialDeriv i w) x, partialDeriv k (partialDeriv i w) x⟫_ℝ) +
        ∫ x, ⟪partialDeriv k G x • partialDeriv i w x, partialDeriv k (partialDeriv i w) x⟫_ℝ := by
    intro i k
    have h3 := (hGw i).integral_inner_partialDeriv (h2 k k) i
    have h4 := (hGw i).integral_inner_partialDeriv (h2 k i) k
    have h5 : ∀ x, partialDeriv i (partialDeriv k (partialDeriv k w)) x =
        partialDeriv k (partialDeriv i (partialDeriv k w)) x := fun x =>
      partialDeriv_comm (h1 k).smooth i k x
    have h6 : ∀ x, partialDeriv i (partialDeriv k w) x = partialDeriv k (partialDeriv i w) x :=
      fun x => partialDeriv_comm hw.smooth i k x
    simp only [h5] at h3
    rw [h3] at h4
    simp only [h6, d1 i k, inner_add_left] at h4
    rw [integral_add (integrable_inner_of_memLp (mG i k) (h2 i k).memLp)
      (integrable_inner_of_memLp (mG' i k) (h2 i k).memLp)] at h4
    linarith
  have s3 : ∑ i, ∫ x, ⟪partialDeriv i (fun x => G x • partialDeriv i w x) x, Δ w x⟫_ℝ =
      ∑ i, ∑ k, ((∫ x, ⟪G x • partialDeriv k (partialDeriv i w) x,
        partialDeriv k (partialDeriv i w) x⟫_ℝ) + ∫ x, ⟪partialDeriv k G x • partialDeriv i w x,
          partialDeriv k (partialDeriv i w) x⟫_ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hΔ, inner_sum]
    rw [integral_finsetSum _ fun k _ => integrable_inner_of_memLp ((hGw i).partialDeriv i).memLp
      (h2 k k).memLp]
    exact Finset.sum_congr rfl fun k _ => s2 i k
  have s4 : ∀ i k, 0 ≤ ∫ x, ⟪G x • partialDeriv k (partialDeriv i w) x,
      partialDeriv k (partialDeriv i w) x⟫_ℝ := fun i k => integral_nonneg fun x => by
    simp only [Pi.zero_apply]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg (hG0 x) (sq_nonneg _)
  have s5 := fun i k => integral_deriv_mul_inner hG (h1 i) k
  rw [s1] at s3
  have s6 : -∑ i, ∑ k, ∫ x, ⟪partialDeriv k (partialDeriv k G) x • partialDeriv i w x,
      partialDeriv i w x⟫_ℝ ≤ 2 * ∑ i, ∑ k, ((∫ x, ⟪G x • partialDeriv k (partialDeriv i w) x,
        partialDeriv k (partialDeriv i w) x⟫_ℝ) + ∫ x, ⟪partialDeriv k G x • partialDeriv i w x,
          partialDeriv k (partialDeriv i w) x⟫_ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
      linarith [s4 i k, s5 i k]
  rw [← s3] at s6
  linarith

/-- **The gradient against a weight.** For `G ≥ 0` with bounded derivatives,
`-∫ ΔG |∇f|² ≤ 2 ∫ G |Δf|² + 2 ∫ ⟨∇G · ∇f, Δf⟩`. -/
theorem TestLimit.integral_laplacian_mul_gradient_le {f : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F} {h : ι → ι → EuclideanSpace ℝ ι → F}
    {u : ℕ → EuclideanSpace ℝ ι → F} (hu : TestLimit u f g h) (hG : ContDiff ℝ ∞ G)
    (hG0 : ∀ x, 0 ≤ G x) {C : ℝ} (hC : ∀ x, |G x| ≤ C) (hC1 : ∀ i x, |partialDeriv i G x| ≤ C)
    (hC2 : ∀ i x, |partialDeriv i (partialDeriv i G) x| ≤ C) :
    -∑ i, ∑ k, ∫ x, ⟪partialDeriv k (partialDeriv k G) x • g i x, g i x⟫_ℝ ≤
      2 * (∫ x, ⟪G x • ∑ i, h i i x, ∑ i, h i i x⟫_ℝ) +
        2 * ∑ i, ∫ x, ⟪partialDeriv i G x • g i x, ∑ i, h i i x⟫_ℝ := by
  have m1 := fun i => contDiff_partialDeriv hG i
  have m2 := fun i => contDiff_partialDeriv (m1 i) i
  have l1 : Tendsto (fun j => -∑ i, ∑ k, ∫ x, ⟪partialDeriv k (partialDeriv k G) x •
      partialDeriv i (u j) x, partialDeriv i (u j) x⟫_ℝ) atTop
      (𝓝 (-∑ i, ∑ k, ∫ x, ⟪partialDeriv k (partialDeriv k G) x • g i x, g i x⟫_ℝ)) :=
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
      ((hu.gradient i).smul (m2 k).continuous.aestronglyMeasurable
        fun x _ => hC2 k x).integral_inner (hu.gradient i)).neg
  have l2 : Tendsto (fun j => 2 * (∫ x, ⟪G x • Δ (u j) x, Δ (u j) x⟫_ℝ) +
      2 * ∑ i, ∫ x, ⟪partialDeriv i G x • partialDeriv i (u j) x, Δ (u j) x⟫_ℝ) atTop
      (𝓝 (2 * (∫ x, ⟪G x • ∑ i, h i i x, ∑ i, h i i x⟫_ℝ) +
        2 * ∑ i, ∫ x, ⟪partialDeriv i G x • g i x, ∑ i, h i i x⟫_ℝ)) :=
    (((hu.laplacian.smul hG.continuous.aestronglyMeasurable
      fun x _ => hC x).integral_inner hu.laplacian).const_mul 2).add
      ((tendsto_finsetSum _ fun i _ => ((hu.gradient i).smul
        (m1 i).continuous.aestronglyMeasurable fun x _ => hC1 i x).integral_inner
          hu.laplacian).const_mul 2)
  exact le_of_tendsto_of_tendsto' l1 l2 fun j => (hu.isTest j).integral_gradient_le hG hG0

/-- **The Laplacian of the square.** `∫ ΔG |f|² = 2 ∫ G (⟨f, Δf⟩ + |∇f|²)`, for `G` that is bounded
with its derivatives. -/
theorem TestLimit.integral_laplacian_mul_sq {f : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F} {h : ι → ι → EuclideanSpace ℝ ι → F}
    {u : ℕ → EuclideanSpace ℝ ι → F} (hu : TestLimit u f g h) (hG : ContDiff ℝ ∞ G)
    {C : ℝ} (hC : ∀ x, |G x| ≤ C) (hC2 : ∀ i x, |partialDeriv i (partialDeriv i G) x| ≤ C) :
    ∑ k, ∫ x, ⟪partialDeriv k (partialDeriv k G) x • f x, f x⟫_ℝ =
      2 * (∫ x, ⟪G x • f x, ∑ i, h i i x⟫_ℝ) + 2 * ∑ k, ∫ x, ⟪G x • g k x, g k x⟫_ℝ := by
  have hGm := hG.continuous.aestronglyMeasurable (μ := (volume : Measure (EuclideanSpace ℝ ι)))
  have key : ∀ v : EuclideanSpace ℝ ι → F, IsTest v →
      ∑ k, ∫ x, ⟪partialDeriv k (partialDeriv k G) x • v x, v x⟫_ℝ =
        2 * (∫ x, ⟪G x • v x, Δ v x⟫_ℝ) +
          2 * ∑ k, ∫ x, ⟪G x • partialDeriv k v x, partialDeriv k v x⟫_ℝ := by
    intro v hv
    have h1 := hv.smul hG
    have h2 : ∀ k, ∫ x, ⟪G x • v x, partialDeriv k (partialDeriv k v) x⟫_ℝ =
        -((∫ x, ⟪G x • partialDeriv k v x, partialDeriv k v x⟫_ℝ) +
          ∫ x, ⟪partialDeriv k G x • v x, partialDeriv k v x⟫_ℝ) := by
      intro k
      rw [h1.integral_inner_partialDeriv (hv.partialDeriv k) k]
      simp only [partialDeriv_smul (hG.differentiable (by simp) _)
        (hv.smooth.differentiable (by simp) _), inner_add_left]
      rw [integral_add (integrable_inner_of_memLp ((hv.partialDeriv k).smul hG).memLp
        (hv.partialDeriv k).memLp) (integrable_inner_of_memLp
          (hv.smul (contDiff_partialDeriv hG k)).memLp (hv.partialDeriv k).memLp)]
    have h3 : ∫ x, ⟪G x • v x, Δ v x⟫_ℝ =
        ∑ k, ∫ x, ⟪G x • v x, partialDeriv k (partialDeriv k v) x⟫_ℝ := by
      simp only [laplacian_eq_sum_partialDeriv hv.smooth, inner_sum]
      exact integral_finsetSum _ fun k _ => integrable_inner_of_memLp h1.memLp
        ((hv.partialDeriv k).partialDeriv k).memLp
    rw [h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linarith [h2 k, integral_deriv_mul_inner hG hv k]
  have l0 := hu.limit.smul hGm fun x _ => hC x
  have l1 := tendsto_finsetSum Finset.univ fun k _ => (hu.limit.smul
    (contDiff_partialDeriv (contDiff_partialDeriv hG k) k).continuous.aestronglyMeasurable
      fun x _ => hC2 k x).integral_inner hu.limit
  have l2 := ((l0.integral_inner hu.laplacian).const_mul 2).add
    ((tendsto_finsetSum Finset.univ fun k _ => ((hu.gradient k).smul hGm
      fun x _ => hC x).integral_inner (hu.gradient k)).const_mul 2)
  simp only [key _ (hu.isTest _)] at l1
  exact tendsto_nhds_unique l1 l2

end MolecularGround
