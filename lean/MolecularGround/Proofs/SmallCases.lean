module

public import MolecularGround.Joins.Descent
public import MolecularGround.Proofs.AtomNucleus
public import MolecularGround.Proofs.FewElectrons

/-!
# The small cases

A ground state of one or two electrons has no zero, and neither has a ground state in the field of
one nucleus at the position of this nucleus (`noZeroInSmallCases`).
-/

open MeasureTheory

public section

namespace MolecularGround

/-- Without nuclei no state has a negative energy. -/
private lemma State.energy_nonneg {mol : Molecule} {n : ℕ} (h : mol.numNuclei = 0)
    (s : State mol n) : 0 ≤ s.energy := by
  have : IsEmpty (Fin mol.numNuclei) := by rw [h]; infer_instance
  refine Finset.sum_nonneg fun σ _ => integral_nonneg fun x => ?_
  have h1 : 0 ≤ mol.coulombEnergy x := by
    simp only [Molecule.coulombEnergy, Molecule.potential, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.sum_const_zero, neg_zero, zero_add]
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
    split_ifs <;> positivity
  positivity

/-- **Small cases.** -/
theorem noZeroInSmallCases (binding : Binding) (escape : EscapeExists) (ion : IonAtInfinity) :
    NoZeroInSmallCases := by
  intro mol n h s hs p hp
  have h1 : s.normSq = 1 := hs.1
  have h2 : s.excess s.energy = 0 := by rw [State.excess, h1, mul_one, sub_self]
  have h3 : s.normSq ≠ 0 := by rw [h1]; exact one_ne_zero
  rcases hp with hn | hp
  · obtain ⟨χ, hχ, hχ0⟩ := exists_spin hn
    exact s.not_vanishesAt_of_spin hs.2.le h2 h3 hχ hχ0
  · refine s.not_vanishesAt_nucleus hs.2.le h2 h3 (Nat.pos_of_ne_zero fun h0 => ?_) hp
    exact (((binding mol n h).2.2.1 s hs).energy_neg escape ion (by omega)).not_ge
      (s.energy_nonneg h0)

end MolecularGround
