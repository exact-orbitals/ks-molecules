module
public import MolecularGround.Analysis.ContinuumRadialIntegrability
open Set Filter Metric MeasureTheory
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumExteriorClassicalGradient (u : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (hH : HasH1Gradient u g) (U : Set R3) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (R : ℝ) (hR : ∀ x:R3,R≤‖x‖ → x∈U) (i : Fin 3) :
    ∀ᵐ x, R≤‖x‖ → g i x=partialDeriv i u x := by
  let K : ℕ → Set R3 := fun n=>closedBall (0:R3) n ∩ {x | R≤‖x‖}
  have hK (n : ℕ) : IsCompact (K n) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKU (n : ℕ) : K n⊆U := fun x hx=>hR x hx.2
  have h (n : ℕ) := continuumPhysicalGradient_ae_compact u g hH U hU hu (K n) (hK n) (hKU n) i
  filter_upwards [ae_all_iff.2 h] with x hx hR'
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact hx n ⟨by simpa [mem_closedBall,dist_zero_right] using hn.le,hR'⟩

theorem continuumExteriorClassicalGradient_memLp (u : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (hH : HasH1Gradient u g) (U : Set R3) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (R : ℝ) (hR : ∀ x:R3,R≤‖x‖ → x∈U) (i : Fin 3) :
    MemLp (partialDeriv i u) 2 (volume.restrict {x:R3 | R≤‖x‖}) := by
  have h := continuumExteriorClassicalGradient u g hH U hU hu R hR i
  have hmeas : MeasurableSet {x:R3 | R≤‖x‖} := measurableSet_le measurable_const measurable_norm
  have he : g i=ᵐ[volume.restrict {x:R3 | R≤‖x‖}] partialDeriv i u :=
    (ae_restrict_iff' hmeas).2 h
  exact (memLp_congr_ae he).1 ((hH.memLp_gradient i).restrict _)

end MolecularGround
