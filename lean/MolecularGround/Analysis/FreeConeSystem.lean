module

public import MolecularGround.Statements.Expansion
public import MolecularGround.Joins.Descent

/-!
# The system of an eigenvector

The components of a localized eigenvector solve the system of the expansion on a cone, with the
grade zero and without a source.
-/

open MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {n m q : ℕ}

/-- The components of a localized eigenvector form a system on the cone of escape, of grade zero and
without a source. -/
theorem IsEscape.freeConeSystem {mol : Molecule} {E D : ℝ}
    {Ψ : Spins n → Config n → ℂ} {e : Division n m q} {C : Set (Config m)}
    (escape : EscapeExists) (ion : IonAtInfinity) (h : IsLocalizedEigenvector mol E Ψ)
    (he : IsEscape Ψ e D C) (hq2 : q ≤ 2) :
    IsConeSystem mol e D (E+1/2*D^2) C (fun _ : Spins n => 0)
      (fun _ => ∅) (fun _ _ _ _ _ => 0) Ψ := by
  obtain ⟨w,hw,-⟩ := ion mol n m q E D Ψ e C h he
  refine ⟨he.leaving_pos,hq2,he.rate_pos,hw.energy_neg escape ion,he.cone,?_,?_,?_,he.weight⟩
  · simp
  · simp
  · intro σ
    refine ⟨(h.solution σ).memH1,?_,fun η hη => ?_⟩
    · exact (integrable_zero (Config n) ℂ volume).locallyIntegrable
    · simp only [Finset.sum_empty,smul_zero,integral_zero]
      rw [show E+1/2*D^2-1/2*D^2=E by ring]
      exact (h.solution σ).equation η hη

end MolecularGround
