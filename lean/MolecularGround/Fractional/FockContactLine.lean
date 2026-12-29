module

public import MolecularGround.Fractional.FockContactSupport
public import MolecularGround.Fractional.SupportingSecant

/-!
# The Coulomb contact line

A certified discrete secant gives the value of the integer energy envelope.
The zero-excess comparison then identifies the support of the Fock state.
-/

open scoped ENNReal

public section

namespace MolecularGround.Fractional

/-- A supporting line with contacts on either side of the mean gives the
value of the full integer energy envelope, including at integral means. -/
theorem IsSupportingSecant.integerEnergyEnvelope_eq {mol : Molecule} {E : ℕ → ℝ}
    {N a b : ℝ} {p q : ℕ} (h : IsSupportingSecant E N p q a b)
    (hE : ∀ n : ℕ, (E n : EReal) = groundEnergy mol n) :
    integerEnergyEnvelope mol N = ((a + b * N : ℝ) : EReal) := by
  unfold integerEnergyEnvelope
  apply le_antisymm
  · refine iSup_le fun l => ?_
    obtain ⟨t, ht₀, ht₁, hmean, henergy⟩ := h.exists_weights
    have hl (n : ℕ) : l.1.1 + l.1.2 * n ≤ E n :=
      EReal.coe_le_coe_iff.1 ((l.2 n).trans_eq (hE n).symm)
    apply EReal.coe_le_coe_iff.2
    calc
      _ = (1 - t) * (l.1.1 + l.1.2 * p) + t * (l.1.1 + l.1.2 * q) := by
        rw [← hmean]
        ring
      _ ≤ (1 - t) * E p + t * E q :=
        add_le_add (mul_le_mul_of_nonneg_left (hl p) (sub_nonneg.mpr ht₁))
          (mul_le_mul_of_nonneg_left (hl q) ht₀.le)
      _ = _ := henergy
  · let line : {l : ℝ × ℝ // ∀ n : ℕ,
        ((l.1 + l.2 * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n} :=
      ⟨(a, b), fun n => (EReal.coe_le_coe_iff.2 (h.lower n)).trans_eq (hE n)⟩
    exact le_iSup (fun l => ((l.1.1 + l.1.2 * N : ℝ) : EReal)) line

/-- At a certified contact line, zero total sector excess gives finite
occupied count support and strict binding at every occupied nonvacuum count. -/
theorem IsSupportingSecant.hasBoundSupport_of_zero_excess {mol : Molecule} {E : ℕ → ℝ}
    {N a b : ℝ} {p q : ℕ} (h : IsSupportingSecant E N p q a b)
    (hE : ∀ n : ℕ, (E n : EReal) = groundEnergy mol n) (Γ : FockEnsemble)
    (hexcess : ∑' n : ℕ, Γ.blockWeight n * ENNReal.ofReal (E n - (a + b * n)) = 0) :
    HasBoundSupport Γ mol :=
  Γ.hasBoundSupport_of_zero_contactExcess mol E a b hE h.lower h.slope_neg h.finite_contacts hexcess

end MolecularGround.Fractional
