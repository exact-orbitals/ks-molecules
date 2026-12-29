module

public import MolecularGround.Fractional.SectorCompactCore
public import MolecularGround.Proofs.AtomNucleus
public import MolecularGround.Proofs.FewElectrons
public import MolecularGround.Statements.Density

/-! The fixed-sector positivity cases that need only the variational ground
energies and the provider's direct few-electron and single-nucleus proofs. -/

open MeasureTheory

public section

namespace MolecularGround.Fractional

/-- Without nuclei the repulsive Coulomb energy has infimum zero in every
sector. The upper bound follows from monotonicity and the vacuum. -/
theorem groundEnergy_eq_zero_of_noNuclei {mol : Molecule} (hmol : mol.numNuclei = 0)
    (n : ℕ) : groundEnergy mol n = 0 := by
  apply le_antisymm
  · calc
      groundEnergy mol n ≤ groundEnergy mol 0 := groundEnergy_antitone mol (Nat.zero_le n)
      _ = 0 := groundEnergy_vacuum mol
  · refine le_iInf fun s => ?_
    have hnuclei : IsEmpty (Fin mol.numNuclei) := by rw [hmol]; infer_instance
    have hpotential (x : Config n) : 0 ≤ mol.coulombEnergy x := by
      simp only [Molecule.coulombEnergy, Molecule.potential, Finset.univ_eq_empty,
        Finset.sum_empty, Finset.sum_const_zero, neg_zero, zero_add]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
        split_ifs <;> positivity
    have henergy : 0 ≤ s.1.energy :=
      Finset.sum_nonneg fun σ _ => integral_nonneg fun x =>
        add_nonneg (by positivity) (mul_nonneg (hpotential x) (sq_nonneg _))
    exact EReal.coe_nonneg.mpr henergy

/-- The provider's two direct positivity arguments apply to every strictly
bound ground state in the small cases. The nuclear existence check follows
from the variational energy comparison. -/
theorem noZeroInSmallCases_of_variationalEnergy : NoZeroInSmallCases := by
  intro mol n hb s hs p hp
  have hnorm : s.normSq = 1 := hs.1
  have hexcess : s.excess s.energy = 0 := by rw [State.excess, hnorm, mul_one, sub_self]
  have hnonzero : s.normSq ≠ 0 := by rw [hnorm]; exact one_ne_zero
  rcases hp with hfew | hnucleus
  · obtain ⟨χ, hχ, hχ0⟩ := exists_spin hfew
    exact s.not_vanishesAt_of_spin hs.2.le hexcess hnonzero hχ hχ0
  · have hm : 0 < mol.numNuclei := Nat.pos_of_ne_zero fun hz => by
      rw [groundEnergy_eq_zero_of_noNuclei hz, groundEnergy_eq_zero_of_noNuclei hz] at hb
      exact lt_irrefl _ hb
    exact s.not_vanishesAt_nucleus hs.2.le hexcess hnonzero hm hnucleus

end MolecularGround.Fractional
