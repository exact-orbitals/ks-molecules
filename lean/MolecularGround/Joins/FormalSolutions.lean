module

public import MolecularGround.Statements.Density
public import MolecularGround.Statements.Expansion
public import MolecularGround.Statements.OneElectron

/-!
# A zero gives a formal solution, and there is none
-/

open MeasureTheory

public section

namespace MolecularGround

/-- The last removals give a formal solution. -/
theorem zero_gives_formal_solution (group : GroupFromOne) (single : SingleFromTwo) :
    ZeroGivesFormalSolution := by
  intro mol hmol n m q E D Ψ e 𝒞 hn h hp he hq
  have hcard : m + q = n := by simpa using Fintype.card_congr e
  rcases hq with rfl | rfl
  · obtain ⟨b, hb, hs⟩ := group mol hmol n m E D Ψ e 𝒞 (by omega) h hp he
    exact ⟨b, hb, .inl hs⟩
  · obtain ⟨b, hb, hs⟩ := single mol hmol n m E D Ψ e 𝒞 h hp he
    exact ⟨b, hb, .inr hs⟩

/-- If some nucleus is not at the origin, there is no formal solution. -/
theorem no_formal_solution (spread : ZeroOnAllLevels) (none : NoZeroOnAllLevels) :
    NoFormalSolution := by
  intro mol hmol b hb
  have h := none mol hmol b hb
  obtain ⟨a, -⟩ := hmol
  exact ⟨fun hs => h (spread mol a.pos b hb (.inl hs)),
    fun hs => h (spread mol a.pos b hb (.inr hs))⟩

end MolecularGround
