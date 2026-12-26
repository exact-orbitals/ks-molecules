module

public import MolecularGround.Analysis.OneElectronSpectral
public import MolecularGround.Statements.Expansion

/-!
# The distance to the next level

For `L < 0` the number zero and all levels of one electron above `L` stay away from `L`. So the
rates of escape that lead to them have a positive lower bound.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- Zero and all levels above `L < 0` have a positive distance from `L`. -/
theorem exists_level_separation (hLevels : OneElectronLevels) (mol : Molecule)
    {L : ℝ} (hL : L < 0) : ∃ δ > 0, δ ≤ -L ∧
      ∀ b, L < b → b < 0 → (∃ u, IsBoundState mol b u) → δ ≤ b - L := by
  classical
  let A : Set ℝ := {b | L < b ∧ b ≤ L/2 ∧ ∃ u, IsBoundState mol b u}
  have hA : A.Finite := ((hLevels mol).1 (L/2) (by linarith)).subset fun b hb =>
    ⟨hb.2.1, hb.2.2⟩
  by_cases hne : A.Nonempty
  · let hfin := hA.toFinset
    have hfinne : hfin.Nonempty := by simpa [hfin] using hne
    let a := hfin.min' hfinne
    have ha : a ∈ A := hA.mem_toFinset.mp (Finset.min'_mem hfin hfinne)
    refine ⟨min (-L/2) (a-L), lt_min (by linarith) (by linarith [ha.1]),
      (min_le_left _ _).trans (by linarith), ?_⟩
    intro b hb hb0 hbound
    by_cases hb' : b ≤ L/2
    · have hba : b ∈ A := ⟨hb, hb', hbound⟩
      have hm : a ≤ b := Finset.min'_le hfin b (hA.mem_toFinset.mpr hba)
      exact (min_le_right _ _).trans (sub_le_sub_right hm L)
    · exact (min_le_left _ _).trans (by linarith)
  · refine ⟨-L/2, by linarith, by linarith, fun b hb hb0 hbound => ?_⟩
    by_cases hb' : b ≤ L/2
    · exact (hne ⟨b, hb, hb', hbound⟩).elim
    · linarith

/-- If `L + ½D²` is zero or a level, then `D` has a positive lower bound that depends only on `L`.
-/
theorem exists_uniform_escape_rate (hLevels : OneElectronLevels) (mol : Molecule)
    {L : ℝ} (hL : L < 0) : ∃ t > 0, t < √(-2 * L) ∧ ∀ D > 0,
      (L + 1 / 2 * D ^ 2 = 0 ∨
        (L + 1 / 2 * D ^ 2 < 0 ∧ ∃ u, IsBoundState mol (L + 1 / 2 * D ^ 2) u)) →
      t < D := by
  obtain ⟨δ, hδ, hδL, hgap⟩ := exists_level_separation hLevels mol hL
  refine ⟨√δ, Real.sqrt_pos.2 hδ, ?_, fun D hD h => ?_⟩
  · apply Real.sqrt_lt_sqrt hδ.le
    linarith
  have hD2 : δ ≤ 1 / 2 * D ^ 2 := by
    rcases h with h | ⟨hneg, hu⟩
    · linarith
    · have h0 : L < L + 1 / 2 * D ^ 2 := by nlinarith [sq_pos_of_pos hD]
      have h1 := hgap _ h0 hneg hu
      linarith
  have h2 : δ < D ^ 2 := by nlinarith [sq_pos_of_pos hD]
  calc √δ < √(D ^ 2) := Real.sqrt_lt_sqrt hδ.le h2
    _ = D := Real.sqrt_sq hD.le

end MolecularGround
