module

public import MolecularGround.Analysis.GroupFormalization
public import MolecularGround.Analysis.EscapeNoFaster
public import MolecularGround.Analysis.LeadingCoefficient

/-!
# One electron stays

If one electron stays, the expansion of an eigenvector with a zero at the origin gives a formal
solution of the electrons that leave. Its first coefficient is not zero, because the eigenvector
does not decay faster in all components.
-/

open MeasureTheory
@[expose] public section
namespace MolecularGround

/-- **One electron stays.** The first coefficient of the expansion is not zero in some component,
and with `l - λ` in place of `l` the expansion is a formal solution. -/
theorem groupFromOne (escape : EscapeExists) (ion : IonAtInfinity) (expand : ConeExpansion) :
    GroupFromOne := by
  intro mol hmol n m E D Ψ e C hm hΨ hz he
  let L := E+1/2*D^2
  have hsys := he.freeConeSystem escape ion hΨ (by omega : (1:ℕ)≤2)
  have h := expand mol n m 1 e D L C (Spins n) (fun _ => 0) (fun _ => ∅)
    (fun _ _ _ _ _ => 0) Ψ hsys
  obtain ⟨F,hreg,hsolve,hzero,hperm,hlead,hdecay,-⟩ := h
  have hn : ∃ σ, ¬ (F σ 0).IsZeroOn C := by
    by_contra! hn
    have hall : ∀ σ s, (F σ s).IsZeroOn C := fun σ =>
      (hsolve.leading he.rate_pos he.leaving_pos hreg he.cone Set.Subset.rfl σ (by simp)).2.2 (hn σ)
    have hfast := (hdecay C Set.Subset.rfl he.cone 0).mp (fun σ _ s => hall σ s)
    exact he.not_all_faster (fun σ => hfast σ (by simp))
  obtain ⟨σ,hσ⟩ := hn
  have hL (X : Config m) (hX : X∈C) :
      IsLocalizedSolution mol L ((F σ 0).value 0 X) ∧
      ∀ l, (F σ 0).value l X = (F σ 0).value 0 X := by
    have h := (hlead σ (by simp)).2 X hX
    exact h
  have hnon : ∃ X∈C, ¬ (F σ 0).value 0 X =ᵐ[volume] 0 := by
    by_contra! h
    apply hσ
    intro l X hX
    rw [(hL X hX).2 l]
    exact h X hX
  have hzero' (s : ℕ) (j : Fin (F σ s).size) :
      VanishesWhen (0:Fin 1) 0 ((F σ s).space j) := hzero σ 0 0 (hz σ (e (Sum.inr 0))) s j
  exact ⟨L, hsys.energy_neg one_pos,
    group_formal_of_cone σ hm he.rate_pos he.cone (hreg σ) hsolve hzero' hL hnon⟩

end MolecularGround
