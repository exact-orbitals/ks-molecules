module

public import MolecularGround.Fractional.FockDephasing

/-!
# Ground support at an exposed mean electron number

The supporting line and the nonnegative excess identify the occupied counts
and their normalized ground-state components.
-/

open MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- Equality with a finite reference trace forces each nonnegative excess
over its reference to vanish. -/
theorem zero_excess_of_tsum_eq_reference {ι : Type*} {value reference excess : ι → ℝ≥0∞}
    (hterm : ∀ i, value i = reference i + excess i)
    (hfinite : ∑' i, reference i ≠ ∞)
    (htotal : ∑' i, value i = ∑' i, reference i) : ∀ i, excess i = 0 := by
  have hsum : (∑' i, reference i) + ∑' i, excess i = (∑' i, reference i) + 0 := by
    rw [← tsum_add, ← tsum_congr hterm, htotal, add_zero]
  exact tsum_eq_zero_iff.1 ((ENNReal.add_right_inj hfinite).1 hsum)

namespace FockEnsemble

/-- A sector has positive probability exactly when some positive-weight
entry has a nonzero component in it. -/
theorem blockWeight_ne_zero_iff (Γ : FockEnsemble) (n : ℕ) :
    Γ.blockWeight n ≠ 0 ↔ ∃ k, Γ.weight k ≠ 0 ∧ 0 < sectorNormSq ((Γ.vector k).wave n) := by
  simp only [blockWeight, ne_eq, tsum_eq_zero_iff, not_forall, mul_eq_zero, not_or,
    ENNReal.coe_eq_zero, ENNReal.ofReal_eq_zero, not_le]

/-- Zero total contact excess bounds the support by the contact set. A
negative slope and the lower bound at the preceding sector force strict
binding for occupied nonvacuum counts. -/
theorem hasBoundSupport_of_zero_contactExcess (Γ : FockEnsemble) (mol : Molecule)
    (E : ℕ → ℝ) (a b : ℝ) (hE : ∀ n, (E n : EReal) = groundEnergy mol n)
    (hLower : ∀ n : ℕ, a + b * n ≤ E n) (hb : b < 0)
    (hfinite : {n : ℕ | E n = a + b * n}.Finite)
    (hexcess : ∑' n : ℕ, Γ.blockWeight n * ENNReal.ofReal (E n - (a + b * n)) = 0) :
    HasBoundSupport Γ mol := by
  have hcontact (n : ℕ) (hn : Γ.blockWeight n ≠ 0) : E n = a + b * n := by
    have hz := (mul_eq_zero.1 (tsum_eq_zero_iff.1 hexcess n)).resolve_left hn
    exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.1 hz)) (hLower n)
  refine ⟨hfinite.subset (fun n hn => hcontact n hn), ?_⟩
  intro n hn
  rw [← hE, ← hE]
  apply EReal.coe_lt_coe_iff.2
  rw [hcontact (n + 1) hn]
  push_cast
  linarith [hLower n]

/-- If the normalized form witnesses have zero total component excess,
every positive-weight, positive-norm component is a sector ground state. -/
theorem component_ground_of_zero_excess (Γ : FockEnsemble) (mol : Molecule)
    (E : ℕ → ℝ) (a b : ℝ) (hE : ∀ n, (E n : EReal) = groundEnergy mol n)
    (hLower : ∀ n : ℕ, a + b * n ≤ E n)
    (s : ℕ → (n : ℕ) → State mol n)
    (hState : ∀ k n, Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
      (s k n).IsNormalized ∧ ∀ σ,
        (s k n).ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ)
    (hexcess : ∑' k, ∑' n, (Γ.weight k : ℝ≥0∞) *
      ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) *
      ENNReal.ofReal ((s k n).energy - (a + b * n)) = 0) :
    ∀ k n, Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
      (s k n).IsGround ∧ ∀ σ, (s k n).ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ := by
  intro k n hk hn
  obtain ⟨hs, hw⟩ := hState k n hk hn
  have h₁ := tsum_eq_zero_iff.1 (tsum_eq_zero_iff.1 hexcess k) n
  have hkw : (Γ.weight k : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hk
  have hnw : ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) ≠ 0 := by simp [hn]
  have h₂ := (mul_eq_zero.1 h₁).resolve_left (mul_ne_zero hkw hnw)
  have hupper : (s k n).energy ≤ a + b * n := sub_nonpos.mp (ENNReal.ofReal_eq_zero.1 h₂)
  have hground : E n ≤ (s k n).energy := by
    apply EReal.coe_le_coe_iff.1
    rw [hE, groundEnergy]
    exact iInf_le _ (⟨s k n, hs⟩ : {s : State mol n // s.IsNormalized})
  refine ⟨⟨hs, ?_⟩, hw⟩
  rw [← hE, EReal.coe_eq_coe_iff]
  exact le_antisymm (hupper.trans (hLower n)) hground

end FockEnsemble

end MolecularGround.Fractional
