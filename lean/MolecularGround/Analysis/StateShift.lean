module

public import MolecularGround.Analysis.Minimizers
public import MolecularGround.Recenter

/-!
# States moved as a whole

All electrons move by the same vector (`State.shift`). The kinetic energy and the repulsion of the
electrons stay the same, so only the attraction by the nuclei changes (`State.pairing_shift`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ}

/-- The change of the attraction when the electrons move by `-a`. -/
def attractionChange (mol : Molecule) (a : R3) (x : Config n) : ℝ :=
  ∑ j, (mol.potential (pos x j) - mol.potential (pos x j - a))

lemma coulombEnergy_sub_diagonal (a : R3) (x : Config n) :
    mol.coulombEnergy (x - diagonal a) = mol.coulombEnergy x + attractionChange mol a x := by
  have h : ∀ j, pos (x - diagonal a) j = pos x j - a := fun j => by
    rw [eq_sub_iff_add_eq, ← pos_add_diagonal, sub_add_cancel]
  simp only [Molecule.coulombEnergy, attractionChange, h, dist_sub_right, Finset.sum_sub_distrib]
  ring

namespace State

variable (s t : State mol n) (a : R3) (E : ℝ)

/-- The state in which all electrons are moved by `-a`. -/
def shift : State mol n :=
  of (fun σ x => s.ψ σ (x + diagonal a)) (fun σ q x => s.grad σ q (x + diagonal a))
    (fun σ => (s.hasH1Gradient σ).translate _) fun π σ => by
      have := (measurePreserving_add_right volume (diagonal (n := n) a)).quasiMeasurePreserving.ae
        (s.antisymmetric π σ)
      simpa only [permute_add_diagonal] using this

lemma normSq_shift : (s.shift a).normSq = s.normSq :=
  Finset.sum_congr rfl fun σ _ => integral_add_right_eq_self (fun x => ‖s.ψ σ x‖ ^ 2) _

lemma gradSq_shift : (s.shift a).gradSq = s.gradSq :=
  Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun q _ =>
    integral_add_right_eq_self (fun x => ‖s.grad σ q x‖ ^ 2) _

/-- The integrand of the pairing after the shift, in the old positions. -/
private lemma pairing_shift_aux (σ : Spins n) :
    Integrable (fun x => attractionChange mol a x * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ) ∧
    ∫ x, (1 / 2 * ∑ q, ⟪(s.shift a).grad σ q x, (t.shift a).grad σ q x⟫_ℝ +
        (mol.coulombEnergy x - E) * ⟪(s.shift a).ψ σ x, (t.shift a).ψ σ x⟫_ℝ) =
      (∫ x, (1 / 2 * ∑ q, ⟪s.grad σ q x, t.grad σ q x⟫_ℝ +
        (mol.coulombEnergy x - E) * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ)) +
          ∫ x, attractionChange mol a x * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ := by
  have i1 := s.integrable_pairing t E σ
  have i2 := ((s.shift a).integrable_pairing (t.shift a) E σ).comp_sub_right (diagonal a)
  have h1 : ∀ x, (1 / 2 * ∑ q, ⟪(s.shift a).grad σ q (x - diagonal a),
        (t.shift a).grad σ q (x - diagonal a)⟫_ℝ + (mol.coulombEnergy (x - diagonal a) - E) *
          ⟪(s.shift a).ψ σ (x - diagonal a), (t.shift a).ψ σ (x - diagonal a)⟫_ℝ) =
      (1 / 2 * ∑ q, ⟪s.grad σ q x, t.grad σ q x⟫_ℝ +
        (mol.coulombEnergy x - E) * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ) +
          attractionChange mol a x * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ := fun x => by
    simp only [shift, of, sub_add_cancel, coulombEnergy_sub_diagonal]
    ring
  have i3 : Integrable fun x => attractionChange mol a x * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ := by
    refine (i2.sub i1).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, h1]
    ring
  refine ⟨i3, ?_⟩
  rw [← integral_add i1 i3, ← integral_sub_right_eq_self _ (diagonal a)]
  exact integral_congr_ae (ae_of_all _ h1)

lemma integrable_attractionChange (σ : Spins n) :
    Integrable fun x => attractionChange mol a x * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ :=
  (s.pairing_shift_aux t a 0 σ).1

/-- **Only the attraction changes.** -/
theorem pairing_shift : (s.shift a).pairing (t.shift a) E = s.pairing t E +
    ∑ σ, ∫ x, attractionChange mol a x * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ := by
  rw [pairing, pairing, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => (s.pairing_shift_aux t a E σ).2

variable {E}

/-- The inequality of Cauchy and Schwarz for the form of `H_n - E`. -/
lemma pairing_sq_le (hE : (E : EReal) ≤ groundEnergy mol n) :
    s.pairing t E ^ 2 ≤ s.excess E * t.excess E := by
  have h := discrim_le_zero (a := t.excess E) (b := 2 * s.pairing t E) (c := s.excess E)
    fun b => by
      have h1 := (s.comb t 1 b).excess_nonneg hE
      rw [excess_comb] at h1
      linarith
  rw [discrim] at h
  linarith

end State

end MolecularGround
