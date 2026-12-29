module

public import MolecularGround.Fractional.TrimerLowestReflection

/-! On the mirror-odd test sector the physical inverse has lower form
bound zero, in the same gauge as the odd zero-mode. -/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

private theorem integral_even_odd_eq_zero {a b : R3 → ℝ}
    (ha : ∀ᵐ x, a (g.reflect x) = -a x) (hb : b ∘ g.reflect =ᵐ[volume] b) :
    (∫ x, a x * b x) = 0 := by
  have he := g.oneBodyMirror_measurePreserving.integral_comp
    g.oneBodyMirror.toHomeomorph.measurableEmbedding (fun x => a x * b x)
  have hneg : (∫ x, a (g.reflect x) * b (g.reflect x)) = -(∫ x, a x * b x) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ha, hb] with x hx hy
    change b (g.reflect x) = b x at hy
    rw [hx, hy, neg_mul]
  linarith

/-- The only strictly negative occupied line is even, hence every bounded
compact odd Sobolev test has nonnegative form energy. -/
theorem odd_compact_form_nonneg {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε)
    (hρ : Continuous ρ) (hN : 2 < N) (hN' : N < 4) (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {a : R3 → ℝ} {da : Fin 3 → R3 → ℝ}
    (ha : IsLocalH1 Set.univ a da) (hca : HasCompactSupport a)
    (hodd : ∀ᵐ x, a (g.reflect x) = -a x) :
    0 ≤ 1 / 2 * (∫ x, ∑ k, da k x ^ 2) + ∫ x, v x * a x ^ 2 := by
  obtain ⟨i, _, _, huniq, hEven⟩ := g.exists_filled_evenLowest h hρ hN hN' hv hvb
  have hz (j : ℕ) (hj : j ∈ F) : ε j * (∫ x, a x * X.orbital j x) ^ 2 = 0 := by
    rw [huniq j ((h.filled j).1 hj)]
    rw [g.integral_even_odd_eq_zero hodd hEven]
    ring
  have hL := h.lower a da (ha.memLp_top hca) hca (ha.hasH1Gradient hca)
  rw [Finset.sum_eq_zero hz] at hL
  exact hL

end MolecularGround.Fractional.EquilateralTrimer
