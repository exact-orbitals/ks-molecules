module

public import MolecularGround.Analysis.Drift

/-!
# The Coulomb energy as a multiplier

The distance of an electron from a nucleus and the distance of two electrons are lengths of relative
positions. So Hardy's inequality applies to both, and the Coulomb energy has a force on functions in
`H¹` with compact support.
-/

open MeasureTheory
open scoped ContDiff InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-- The position of electron `j` as a linear map. -/
def posL (j : Fin n) : Config n →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pos x j
      map_add' := fun _ _ => by ext; simp [pos]
      map_smul' := fun _ _ => by ext; simp [pos] }

@[simp] lemma posL_apply (j : Fin n) (x : Config n) : posL j x = pos x j := rfl

lemma continuous_pos (j : Fin n) : Continuous fun x : Config n => pos x j := (posL j).continuous

lemma isRelative_posL (j : Fin n) : IsRelative (posL j) fun a => (j, a) := by
  intro a
  ext b
  simp [pos]

lemma isRelative_sub {j k : Fin n} (h : j ≠ k) : IsRelative (posL j - posL k) fun a => (j, a) := by
  intro a
  ext b
  simp [pos, h.symm]

/-- The Coulomb energy has a force. -/
lemma HasForce.coulombEnergy (mol : Molecule) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : Config n → F}
    {g : Fin n × Fin 3 → Config n → F} {W : Config n → ℝ} (hc : HasCompactSupport f)
    (h : HasH1Gradient f g) (hW : ContDiff ℝ ∞ W) : HasForce W f g mol.coulombEnergy := by
  have h1 : HasForce W f g fun x => ∑ j, mol.potential (pos x j) := by
    refine HasForce.sum fun j _ => HasForce.sum fun a _ => ?_
    simpa only [posL_apply, ← dist_eq_norm, ← div_eq_mul_inv] using
      (HasForce.of_relative hc h hW (isRelative_posL j) (mol.position a)).const_mul (mol.charge a)
  have h2 : HasForce W f g fun x =>
      ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0 := by
    refine HasForce.sum fun j _ => HasForce.sum fun k _ => ?_
    by_cases hjk : j < k
    · simpa [hjk, dist_eq_norm] using
        HasForce.of_relative hc h hW (isRelative_sub hjk.ne) 0
    · simpa [hjk] using HasForce.zero
  have h3 := (h1.const_mul (-1)).add h2
  simp only [neg_one_mul] at h3
  exact h3

end MolecularGround
