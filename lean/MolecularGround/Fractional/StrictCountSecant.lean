module

public import MolecularGround.Fractional.SupportingSecant

/-! Supporting lines at positive means up to a strictly bound count. -/

open Filter Topology

public section

namespace MolecularGround.Fractional

/-- Every positive contact of a decreasing affine minorant is a strict drop. -/
theorem strict_drop_of_contact {E : ℕ → ℝ} {a b : ℝ}
    (hb : b < 0) (hLower : ∀ j : ℕ, a + b * j ≤ E j)
    {n : ℕ} (hn : 0 < n) (hc : E n = a + b * n) : E n < E (n - 1) := by
  rw [hc]
  refine lt_of_lt_of_le ?_ (hLower (n - 1))
  rw [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one, mul_sub, mul_one]
  linarith

/-- The secant at the first strict drop at or above the mean still brackets
the mean. Otherwise its left contact would be an earlier eligible drop. -/
theorem exists_supportingSecant_of_strictCount (E : ℕ → ℝ) {N : ℝ}
    (hN : 0 < N) (hmono : Antitone E)
    (hdrop : ∃ r : ℕ, ⌈N⌉₊ ≤ r ∧ E r < E (r - 1))
    (hlimit : Tendsto (fun j : ℕ => E j / (j : ℝ)) atTop (𝓝 0)) :
    ∃ (p q : ℕ) (a b : ℝ), IsSupportingSecant E N p q a b := by
  classical
  let r := Nat.find hdrop
  have hr : ⌈N⌉₊ ≤ r ∧ E r < E (r - 1) := Nat.find_spec hdrop
  have hNr : N ≤ (r : ℝ) := Nat.ceil_le.mp hr.1
  obtain ⟨p, q, a, b, h⟩ := exists_supportingSecant E (hN.trans_le hNr) hmono
    (by simpa using hr.2) hlimit
  refine ⟨p, q, a, b, ?_, hNr.trans h.right, h.slope_neg, h.lower,
    h.left_contact, h.right_contact, h.finite_contacts⟩
  apply Nat.lt_ceil.mp
  apply lt_of_not_ge
  intro hcp
  have hp : 0 < p := (Nat.ceil_pos.mpr hN).trans_le hcp
  have hpr : p < r := by exact_mod_cast h.left
  exact Nat.find_min hdrop hpr
    ⟨hcp, strict_drop_of_contact h.slope_neg h.lower hp h.left_contact⟩

end MolecularGround.Fractional
