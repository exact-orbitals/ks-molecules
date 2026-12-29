module

public import MolecularGround.Fractional.TrimerNeutralDensityFloor
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Vanishing of the actual physical neutral norm at spatial infinity. -/

open ENNReal Filter MeasureTheory Metric Set Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Positive superlevel sets of an integrable uniformly continuous density
are bounded. -/
theorem uniformContinuous_integrable_decay {ρ : R3 → ℝ}
    (hρ : UniformContinuous ρ) (hInt : Integrable ρ) :
    ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → ρ x < ε := by
  intro ε hε
  obtain ⟨d, hd, hOsc⟩ := Metric.uniformContinuous_iff.1 hρ (ε / 2) (by positivity)
  let A : Set R3 := {x | ε / 2 ≤ ρ x}
  have hA : MeasurableSet A := (isClosed_le continuous_const hρ.continuous).measurableSet
  have hAf : volume A ≠ ∞ := (hInt.measure_ge_lt_top (show 0 < ε / 2 by positivity)).ne
  let M := volume (ball (0 : R3) d)
  have hM : M ≠ 0 := (isOpen_ball.measure_pos volume ⟨(0 : R3), mem_ball_self hd⟩).ne'
  obtain ⟨K, _, hK, hSmall⟩ := hA.exists_isCompact_sdiff_lt hAf hM
  obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall (0 : R3)
  refine ⟨S + d, fun x hx => ?_⟩
  by_contra! hLarge
  have hSub : ball x d ⊆ A \ K := by
    intro y hy
    have hdy : ‖y - x‖ < d := by simpa only [mem_ball, dist_eq_norm] using hy
    have hxy := hOsc (show dist y x < d from hy)
    rw [Real.dist_eq] at hxy
    refine ⟨(show ε / 2 ≤ ρ y by linarith only [(abs_lt.1 hxy).1, hLarge]), fun hyK => ?_⟩
    have hyS : ‖y‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hS hyK
    have hTriangle := norm_add_le (x - y) y
    rw [sub_add_cancel] at hTriangle
    rw [norm_sub_rev] at hdy
    linarith only [hTriangle, hdy, hyS, hx]
  have hCompare := measure_mono (μ := volume) hSub
  have hBall : volume (ball x d) = M := by
    dsimp only [M]
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  rw [hBall] at hCompare
  exact hSmall.not_ge hCompare

/-- The actual normalized neutral density gives a tagged norm tending to zero at infinity. -/
theorem neutralNorm_decay {mol : Molecule} {s : State mol 3} (hs : s.IsGround)
    {ρ : R3 → ℝ} (hρ : ρ =ᵐ[volume] densityOf s.spinor) (hc : Continuous ρ) :
    ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → Real.sqrt (ρ x) < ε := by
  obtain ⟨ρ', K, hρ', hLip, hNonneg, ⟨G, hG⟩, _⟩ :=
    (neutralSpinor_groundH2 hs).exists_lipschitz_density
  have he : ρ = ρ' := Measure.eq_of_ae_eq (hρ.trans hρ'.symm) hc hLip.continuous
  subst ρ'
  have hInt : Integrable ρ := by
    exact (hG.memLp.integrable_norm_pow two_ne_zero).congr
      (ae_of_all _ fun y => by
        change ‖Real.sqrt (ρ y)‖ ^ 2 = ρ y
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hNonneg y)])
  intro ε hε
  obtain ⟨S, hS⟩ := uniformContinuous_integrable_decay hLip.uniformContinuous hInt (ε ^ 2) (by positivity)
  refine ⟨S, fun x hx => ?_⟩
  exact (Real.sqrt_lt' (by positivity)).2 (hS x hx)

end MolecularGround.Fractional.ReciprocalCrossing
