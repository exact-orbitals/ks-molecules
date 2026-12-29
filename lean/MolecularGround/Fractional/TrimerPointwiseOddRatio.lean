module

public import MolecularGround.Fractional.TrimerOddRatioConsumer
public import Mathlib.Topology.Order.Lattice

/-! Pointwise gauge inequalities on smooth crossing patches. -/

open Filter MeasureTheory Set
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem continuousOn_laplacian {Ω : Set R3} (hΩ : IsOpen Ω)
    {f : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) : ContinuousOn (Δ f) Ω := by
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    (contDiffOn_partialDeriv hΩ (contDiffOn_partialDeriv hΩ hf i) i).continuousOn).congr ?_
  intro x hx
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _), iteratedFDeriv_two_apply]
  simp

/-- A smooth gauge has a continuous differential expression wherever the
gauge amplitude is nonzero. -/
theorem continuousOn_gaugeDrift {Ω : Set R3} (hΩ : IsOpen Ω)
    {A f : R3 → ℝ} (hA : ContDiffOn ℝ ∞ A Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hAnz : ∀ x ∈ Ω, A x ≠ 0) : ContinuousOn (gaugeDrift A f) Ω := by
  unfold gaugeDrift
  change ContinuousOn (fun x => Δ f x + 2 * ∑ i, (partialDeriv i A x / A x) * partialDeriv i f x) Ω
  refine (continuousOn_laplacian hΩ hf).add (continuousOn_const.mul ?_)
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    (((contDiffOn_partialDeriv hΩ hA i).continuousOn.div hA.continuousOn hAnz).mul
      (contDiffOn_partialDeriv hΩ hf i).continuousOn)

/-- The almost-everywhere carrier inequality holds at every point of a
smooth comparison patch. -/
theorem gaugeDrift_nonpos_of_ae {Ω : Set R3} (hΩ : IsOpen Ω)
    {A f : R3 → ℝ} (hA : ContDiffOn ℝ ∞ A Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hAnz : ∀ x ∈ Ω, A x ≠ 0)
    (h : ∀ᵐ x, x ∈ Ω → gaugeDrift A f x ≤ 0) :
    ∀ x ∈ Ω, gaugeDrift A f x ≤ 0 := by
  have hC := continuousOn_gaugeDrift hΩ hA hf hAnz
  have he : EqOn (fun x => max (gaugeDrift A f x) 0) 0 Ω := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hΩ
      (hC.sup continuousOn_const) continuousOn_const
    apply (ae_restrict_iff' hΩ.measurableSet).2
    exact h.mono fun x hx hxΩ => max_eq_right (hx hxΩ)
  exact fun x hx => (le_max_left _ _).trans_eq (he hx)

end MolecularGround.Fractional.ReciprocalCrossing
