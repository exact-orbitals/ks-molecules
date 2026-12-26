module

public import MolecularGround.Analysis.ContinuumPairings
public import MolecularGround.Statements.OneElectron

/-! # Finite sums of level projections

In `Continuum` the hypothesis is about coordinate representatives of level projections. These
lemmas turn it into the vanishing of a finite sum of scalar products in `L²`. The single products
need not vanish.
-/

open Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- The cancellation at a negative level, as the vanishing of a finite sum of matrix elements. -/
theorem continuum_level_cancellation_toLp
    (mol : Molecule) {M : ℕ} (g f : Fin M → R3 → ℂ)
    (hg : ∀ i, MemLp (g i) 2 volume) (hf : ∀ i, MemLp (f i) 2 volume)
    (hzero : ∀ b < 0, ∀ v : Fin M → R3 → ℂ,
      (∀ i, IsLevelPart mol b (f i) (v i)) →
      ∑ i, ∫ y, inner ℂ (g i y) (v i y) = 0)
    (P : ℝ → (Lp ℂ 2 (volume : Measure R3)) →L[ℂ] Lp ℂ 2 (volume : Measure R3))
    (hrep : ∀ b < 0, ∀ i, ∃ v, IsLevelPart mol b (f i) v ∧
      ((P b ((hf i).toLp (f i))) : R3 → ℂ) =ᵐ[volume] v) :
    ∀ b < 0, continuumPairing (fun i => (hg i).toLp (g i))
      (fun i => (hf i).toLp (f i)) (P b) = 0 := by
  intro b hb
  choose v hv hv' using hrep b hb
  rw [← hzero b hb v hv]
  unfold continuumPairing
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hg i).coeFn_toLp, hv' i] with x hx hy
  simp [hx, hy]

end MolecularGround
