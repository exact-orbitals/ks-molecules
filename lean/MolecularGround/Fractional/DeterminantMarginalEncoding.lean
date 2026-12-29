module

public import MolecularGround.Fractional.LocalEquationsGiveGround

/-!
# Encoding a countable determinant law on the natural numbers

The extra indices outside the embedding carry zero probability.
-/

public section

namespace MolecularGround.Fractional

variable {N : ℝ}

/-- Index any countable law by natural numbers, preserving every marginal. -/
theorem HasDeterminantMarginals.of_countable {X : DensityMatrix ℂ N} {α : Type} [Countable α]
    (S : α → Finset (ℕ × Fin 2)) (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : HasSum p 1)
    (hc : ∀ a, p a ≠ 0 → (S a).card = ⌊N⌋₊ ∨ (S a).card = ⌈N⌉₊)
    (hm : ∀ i s, HasSum (fun a => if (i, s) ∈ S a then p a else 0) (X.occupation i / 2)) :
    HasDeterminantMarginals X := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat α
  let P : ℕ → ℝ := Function.extend e p 0
  let D : ℕ → Finset (ℕ × Fin 2) := Function.extend e S (fun _ => ∅)
  have hP : ∀ a, P (e a) = p a := fun a => he.extend_apply _ _ _
  have hD : ∀ a, D (e a) = S a := fun a => he.extend_apply _ _ _
  have hz : ∀ k ∉ Set.range e, P k = 0 := fun k hk =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hk ⟨a, ha⟩
  unfold HasDeterminantMarginals
  refine ⟨D, P, fun k => ?_, (he.hasSum_iff hz).mp (hs.congr_fun hP),
    fun k hk => ?_, fun i s => ?_⟩
  · by_cases h : k ∈ Set.range e
    · obtain ⟨a, rfl⟩ := h
      rw [hP]
      exact hp _
    · exact (hz k h).ge
  · obtain ⟨a, rfl⟩ : k ∈ Set.range e := by_contra fun h => hk (hz k h)
    rw [hP] at hk
    rw [hD]
    exact hc a hk
  · rw [← he.hasSum_iff fun k hk => by simp [hz k hk]]
    exact (hm i s).congr_fun fun a => by simp only [Function.comp_apply, hP, hD]

end MolecularGround.Fractional
