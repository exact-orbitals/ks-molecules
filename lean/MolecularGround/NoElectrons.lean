module

public import MolecularGround.MainDefinitions

/-!
# No electrons

The energy of no electrons is zero. So for one electron the hypothesis of the main theorems says
that the ground-state energy is negative.
-/

open MeasureTheory

public section

namespace MolecularGround

/-- The ground-state energy of no electrons is zero. -/
theorem groundEnergy_zero (mol : Molecule) : groundEnergy mol 0 = 0 := by
  have henergy : ∀ s : State mol 0, s.energy = 0 := fun s => by
    simp [State.energy, Molecule.coulombEnergy]
  have hvol : (volume : Measure (Config 0)) = Measure.dirac 0 :=
    volume_euclideanSpace_eq_dirac _
  let s : State mol 0 :=
    { ψ := fun _ _ => 1
      grad := fun _ q => q.1.elim0
      hasH1Gradient := fun _ =>
        { memLp := by rw [hvol]; exact memLp_const 1
          memLp_gradient := fun q => q.1.elim0
          weak := fun _ _ q => q.1.elim0 }
      antisymmetric := fun π _ => ae_of_all _ fun _ => by simp [Subsingleton.elim π 1]
      integrable_coulomb := fun _ => by simp [Molecule.coulombEnergy] }
  have hs : s.IsNormalized := by simp [State.IsNormalized, s, hvol]
  have : Nonempty {s : State mol 0 // s.IsNormalized} := ⟨⟨s, hs⟩⟩
  simp [groundEnergy, henergy]

end MolecularGround
