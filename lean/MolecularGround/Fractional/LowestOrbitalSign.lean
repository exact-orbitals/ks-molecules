module

public import MolecularGround.Fractional.PositiveLowestOrbital

/-!
# A positive sign for the original lowest orbital

The original orbital and its modulus solve the same local equation. Their sum is
nonnegative, so it is either zero almost everywhere or positive almost everywhere.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

public section

namespace MolecularGround.Fractional

/-- If both a real orbital and its modulus solve the same local equation, then
the orbital has a single sign almost everywhere. -/
theorem orbital_constant_sign {v φ : R3 → ℝ} {dφ dabs : Fin 3 → R3 → ℝ} {ε : ℝ}
    (h : IsOrbitalSolution v φ dφ ε)
    (habs : IsOrbitalSolution v (fun x => ‖φ x‖) dabs ε)
    (hv : LocallyIntegrable v volume)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ᵐ x, c * φ x = ‖φ x‖ := by
  let ψ := fun x => φ x + ‖φ x‖
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => by
    dsimp [ψ]
    linarith [neg_le_abs (φ x)]
  by_cases hz : ψ =ᵐ[volume] 0
  · refine ⟨-1, Or.inr rfl, hz.mono fun x hx => ?_⟩
    change φ x + ‖φ x‖ = 0 at hx
    linarith
  · have hψ : IsOrbitalSolution v ψ (fun i x => dφ i x + dabs i x) ε := by
      refine ⟨h.hasH1Gradient.add habs.hasH1Gradient, h.bounded.add habs.bounded, ?_⟩
      intro a da ha hc
      have hφI := integral_formDensity hv ε ha hc h.isLocalH1
      have hAbsI := integral_formDensity hv ε ha hc habs.isLocalH1
      have hzφ : (∫ x, formDensity v ε a da φ dφ x) = 0 := by
        rw [hφI.2, h.equation a da ha hc, sub_self]
      have hzAbs : (∫ x, formDensity v ε a da (fun x => ‖φ x‖) dabs x) = 0 := by
        rw [hAbsI.2, habs.equation a da ha hc, sub_self]
      have hψI := integral_formDensity hv ε ha hc (h.isLocalH1.add habs.isLocalH1)
      have hadd : (fun x => formDensity v ε a da ψ (fun i y => dφ i y + dabs i y) x) =
          fun x => formDensity v ε a da φ dφ x +
            formDensity v ε a da (fun y => ‖φ y‖) dabs x := by
        funext x
        simp only [formDensity, ψ, mul_add, Finset.sum_add_distrib]
        ring
      have hzero : ∫ x, formDensity v ε a da ψ (fun i y => dφ i y + dabs i y) x = 0 := by
        rw [hadd, integral_add hφI.1 hAbsI.1, hzφ, hzAbs, add_zero]
      have heq := hψI.2
      change (∫ x, formDensity v ε a da ψ (fun i y => dφ i y + dabs i y) x) = _ at heq
      rw [hzero] at heq
      linarith
    have hpos : ∀ᵐ x, 0 < ψ x := by
      choose m hm0 hm using fun n : ℕ => hψ.exists_pos_le hv hvb (ae_of_all _ hψ0) hz (n : ℝ)
      filter_upwards [ae_all_iff.2 hm] with x hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact (hm0 n).trans_le (hx n hn)
    refine ⟨1, Or.inl rfl, hpos.mono fun x hx => ?_⟩
    have hp : 0 ≤ φ x := by
      by_contra! hn
      simp [ψ, Real.norm_eq_abs, abs_of_neg hn] at hx
    simp [Real.norm_eq_abs, abs_of_nonneg hp]

/-- The same occupied lowest orbital can be made positive by one constant sign.
The positive lower bounds are inherited from its modulus. -/
theorem SolvesLocalPotentialEquations.exists_positive_signed_lowest
    {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ}
    {g : ℕ → Fin 3 → R3 → ℝ} (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hρ : Continuous ρ) (hN : 0 < N)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C) :
    ∃ (i : ℕ) (c : ℝ), X.occupation i ≠ 0 ∧ ε i ≤ 0 ∧ (∀ j ∈ F, ε i ≤ ε j) ∧
      (c = 1 ∨ c = -1) ∧
      (∀ᵐ x, c * X.orbital i x = ‖X.orbital i x‖) ∧
      ∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ c * X.orbital i x := by
  obtain ⟨i, hi, hneg, hmin, habs, hpos⟩ := h.exists_positive_lowest hρ hN hvb
  obtain ⟨c, hc, hsign⟩ := orbital_constant_sign (h.isOrbitalSolution hρ hi) habs
    h.locallyIntegrable hvb
  refine ⟨i, c, hi, hneg, hmin, hc, hsign, fun R => ?_⟩
  obtain ⟨m, hm, hR⟩ := hpos R
  refine ⟨m, hm, ?_⟩
  filter_upwards [hR, hsign] with x hx hsignx hball
  rw [hsignx]
  exact hx hball

end MolecularGround.Fractional
