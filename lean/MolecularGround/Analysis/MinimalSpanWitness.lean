module
public import MolecularGround.Analysis.FiniteSpanWitness
open MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround

/-- Choose generators with no redundant vector. A minimum cardinal
finite generating subset permits coordinate reconstruction at the selected
evaluations, even if the initially supplied space was redundant. -/
theorem exists_minimal_span_subset {V : Type*} [AddCommGroup V] [Module ℂ V]
    [IsNoetherian ℂ V] [DecidableEq V] (S : Set V) :
    ∃ T : Finset V, (T:Set V)⊆S ∧ Submodule.span ℂ (T:Set V)=Submodule.span ℂ S ∧
      ∀ x∈T, x∉Submodule.span ℂ ((T.erase x : Finset V):Set V) := by
  classical
  have hex : ∃ n : ℕ, ∃ T : Finset V, T.card=n ∧
      (T:Set V)⊆S ∧ Submodule.span ℂ (T:Set V)=Submodule.span ℂ S := by
    obtain ⟨T,hT,hS⟩ := exists_finset_span_subset S
    exact ⟨T.card,T,rfl,hT,hS⟩
  let n := Nat.find hex
  obtain ⟨T,hcard,hT,hspan⟩ := Nat.find_spec hex
  refine ⟨T,hT,hspan,fun x hx hmem => ?_⟩
  let U := T.erase x
  have hUT : (U:Set V)⊆(T:Set V) := by
    exact Finset.coe_subset.2 (Finset.erase_subset _ _)
  have hUspan : Submodule.span ℂ (U:Set V)=Submodule.span ℂ (T:Set V) := by
    apply le_antisymm (Submodule.span_mono hUT)
    refine Submodule.span_le.2 fun y hy => ?_
    by_cases hxy : y=x
    · subst y
      exact hmem
    · exact Submodule.subset_span (Finset.mem_erase.2 ⟨hxy,hy⟩)
  have hmin := Nat.find_min' hex (show ∃ T' : Finset V, T'.card=U.card ∧
      (T':Set V)⊆S ∧ Submodule.span ℂ (T':Set V)=Submodule.span ℂ S from
      ⟨U,rfl,hUT.trans hT,hUspan.trans hspan⟩)
  have hlt : U.card<T.card := Finset.card_erase_lt_of_mem hx
  exact (not_lt_of_ge hmin) (hlt.trans_eq hcard)

end MolecularGround
