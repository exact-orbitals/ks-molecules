module

public import MolecularGround.Fractional.TrimerNeutralDensityFloor
public import MolecularGround.Fractional.TrimerNeutralNormKato
public import MolecularGround.Analysis.BoundedGradient

/-! The physical weak inequality for the spin-summed neutral norm. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Exterior scalar potential from the actual ionic floor. -/
def neutralExteriorPotential {mol : Molecule} (s : State mol 3) (ion : State mol 2)
    (C D : ℝ) (y : R3) : ℝ :=
  ion.energy - s.energy - 1 / ‖y‖ - ((6 + 2 * C) * D) / ‖y‖ ^ 2

/-- The actual spin-summed neutral norm satisfies the scalar weak exterior
inequality at the true ionization energy. The domain and constants are
uniform in the large equilateral spacing and the ground state witnesses. -/
theorem eventually_neutralNormWeakLower :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ k, ‖g.position k‖ ≤ D) →
      ∀ (s : State g.molecule 3) (ion : State g.molecule 2), s.IsGround → ion.IsGround →
      ∃ ρ : R3 → ℝ, (ρ =ᵐ[volume] densityOf s.spinor) ∧ Continuous ρ ∧
        (∀ y, 0 ≤ ρ y) ∧ (∃ G, HasH1Gradient (fun y => Real.sqrt (ρ y)) G) ∧
        ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ {y | max (2 * D) (4 / δ) < ‖y‖} →
          (∀ y, 0 ≤ η y) →
          (∫ y, 2 * neutralExteriorPotential s ion C D y * Real.sqrt (ρ y) * η y) ≤
            ∫ y, Δ η y * Real.sqrt (ρ y) := by
  obtain ⟨C, δ, hC, hδ, hFloor⟩ := eventually_neutralDensityLaplacian_lower
  refine ⟨C, δ, hC, hδ, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hFloor] with D hD hFloor g hN s ion hS hI
  let Ω : Set R3 := {y | max (2 * D) (4 / δ) < ‖y‖}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hR (y : R3) (hy : y ∈ Ω) : 2 * D < ‖y‖ :=
    lt_of_le_of_lt (le_max_left _ _) hy
  have hp (y : R3) (hy : y ∈ Ω) : 0 < ‖y‖ := by linarith only [hD, hR y hy]
  have hOff : Ω ⊆ (range g.molecule.position)ᶜ := by
    intro y hy ⟨a, ha⟩
    have h := hN a
    change ‖g.molecule.position a‖ ≤ D at h
    rw [ha] at h
    linarith only [hD, hR y hy, h]
  obtain ⟨ρ, hρ, hc, hNonneg, hf, hl, hGrad⟩ := neutralSmoothDensityData hS
  obtain ⟨ρ', K, hρ', hLip, _, ⟨G, hG⟩, _⟩ :=
    (neutralSpinor_groundH2 hS).exists_lipschitz_density
  have hh : HasH1Gradient (fun y => Real.sqrt (ρ y)) G :=
    hG.congr_ae ((hρ.trans hρ'.symm).mono fun _ hy => congrArg Real.sqrt hy)
  refine ⟨ρ, hρ, hc, hNonneg, ⟨G, hh⟩, ?_⟩
  have hs : ContDiffOn ℝ ∞ ρ Ω := hf.mono hOff
  have hn : ContinuousOn (fun y : R3 => ‖y‖) Ω := continuous_norm.continuousOn
  have hv : ContinuousOn (neutralExteriorPotential s ion C D) Ω :=
    (continuousOn_const.sub (continuousOn_const.div hn fun y hy => (hp y hy).ne')).sub
      (continuousOn_const.div (hn.pow 2) fun y hy => pow_ne_zero _ (hp y hy).ne')
  have hEq : ∀ᵐ y, y ∈ Ω → 0 ≤ neutralTaggedKinetic s y ∧
      4 * neutralExteriorPotential s ion C D y * ρ y + 2 * neutralTaggedKinetic s y ≤ Δ ρ y ∧
      (∑ i, partialDeriv i ρ y ^ 2) ≤ 4 * ρ y * neutralTaggedKinetic s y := by
    filter_upwards [hρ, hGrad, hl.ae_eq_sum_partialDeriv hΩ hs, hFloor g hN s ion hI]
      with y hyρ hyG hyl hyF
    intro hy
    have hδy : 4 / ‖y‖ ≤ δ := by
      apply (div_le_iff₀ (hp y hy)).2
      have hr : 4 / δ ≤ ‖y‖ := (le_max_right _ _).trans (le_of_lt hy)
      have hr' := (div_le_iff₀ hδ).1 hr
      simpa only [mul_comm] using hr'
    refine ⟨?_, ?_, hyG (hOff hy)⟩
    · unfold neutralTaggedKinetic onePoint
      exact Finset.sum_nonneg fun j _ =>
        integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
    · rw [real_laplacian_sum_on hΩ hs hy, ← hyl hy, hyρ]
      exact hyF (hR y hy).le hδy
  exact fun η hη hηs hη₀ =>
    density_sqrt_weak_lower hΩ hs (fun y _ => hNonneg y) hv hEq hη hηs hη₀

end MolecularGround.Fractional.ReciprocalCrossing
