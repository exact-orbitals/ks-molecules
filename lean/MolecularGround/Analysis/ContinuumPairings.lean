module

public import Mathlib

/-! # Finite sums of spectral pairings

One scalar functional on bounded operators has the finite sum `∑ i, ⟨g i, A f i⟩` as its value at
`A`. The lemmas are about the sum, and the single summands need not vanish.
-/

open Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The summed scalar pairing on bounded operators; no positivity or termwise cancellation. -/
def continuumPairing {M : ℕ} (g f : Fin M → H) (A : H →L[ℂ] H) : ℂ :=
  ∑ i, inner ℂ (g i) (A (f i))

theorem continuumPairing_id {M : ℕ} (g f : Fin M → H) :
    continuumPairing g f (ContinuousLinearMap.id ℂ H) = ∑ i, inner ℂ (g i) (f i) := by
  rfl

section L2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Matrix elements in `L²` as integrals over `ℝ³`. -/
theorem continuumPairing_id_toLp {M : ℕ} (g f : Fin M → X → ℂ)
    (hg : ∀ i, MemLp (g i) 2 μ) (hf : ∀ i, MemLp (f i) 2 μ) :
    continuumPairing (fun i => (hg i).toLp (g i)) (fun i => (hf i).toLp (f i))
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) =
      ∑ i, ∫ x, inner ℂ (g i x) (f i x) ∂μ := by
  rw [continuumPairing_id]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hg i).coeFn_toLp, (hf i).coeFn_toLp] with x hx hy
  simp [hx, hy]

end L2

/-- A function with an exponential weight in `L²` is in `L²`. -/
theorem continuum_memLp_of_weight {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (r : X → ℝ) (hrm : Measurable r) (hr : ∀ x, 0 ≤ r x)
    (f : X → ℂ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hf : MemLp (fun x => Real.exp (κ * r x) • f x) 2 μ) :
    MemLp f 2 μ := by
  have hmeas : AEStronglyMeasurable f μ := by
    have hh : AEStronglyMeasurable (fun x => Real.exp (-(κ * r x))) μ :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hrm).neg).aestronglyMeasurable
    have h := hh.smul hf.aestronglyMeasurable
    convert h using 1
    ext x
    change f x = Real.exp (-(κ * r x)) • (Real.exp (κ * r x) • f x)
    rw [← mul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  refine hf.norm.mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hx : 1 ≤ Real.exp (κ * r x) := Real.one_le_exp_iff.2 (mul_nonneg hκ (hr x))
  nlinarith [norm_nonneg (f x), mul_nonneg (sub_nonneg.2 hx) (norm_nonneg (f x))]

end MolecularGround
