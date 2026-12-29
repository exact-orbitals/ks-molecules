module

public import MolecularGround.Fractional.TrimerDirichletPlaneCutoff

/-! Integrating the normal-slice zero trace estimate gives the
multidimensional strip cutoff bound. -/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- The strip cutoff bound integrates uniformly over arbitrary spectators.
The normal direction is the real interval, and only the slice
Newton–Leibniz and zero trace enter. -/
theorem dirichlet_strip_prod_mass_le {α H : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u du : α → ℝ → H} {δ : ℝ} (hδ : 0 < δ)
    (hU : Integrable (fun z : α × ℝ => ‖u z.1 z.2‖ ^ 2) (μ.prod (volume.restrict (Set.Ioc 0 δ))))
    (hD : Integrable (fun z : α × ℝ => ‖du z.1 z.2‖ ^ 2) (μ.prod (volume.restrict (Set.Ioc 0 δ))))
    (hL : ∀ᵐ y ∂μ, MemLp (du y) 2 (volume.restrict (Set.Ioc 0 δ)))
    (hF : ∀ᵐ y ∂μ, ∀ s ∈ Set.Icc 0 δ, (∫ x in Set.Ioc 0 s, du y x) = u y s) :
    (∫ z : α × ℝ, ‖u z.1 z.2‖ ^ 2 ∂μ.prod (volume.restrict (Set.Ioc 0 δ))) ≤
      δ ^ 2 / 2 * ∫ z : α × ℝ, ‖du z.1 z.2‖ ^ 2 ∂μ.prod (volume.restrict (Set.Ioc 0 δ)) := by
  rw [integral_prod _ hU, integral_prod _ hD, ← integral_const_mul]
  refine integral_mono_ae hU.integral_prod_left (hD.integral_prod_left.const_mul _) ?_
  filter_upwards [hU.prod_right_ae, hL, hF] with y hUy hLy hFy
  exact dirichlet_strip_mass_le hδ hLy hFy hUy

end MolecularGround.Fractional
