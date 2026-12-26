module

public import MolecularGround.Analysis.AverageBounds
public import MolecularGround.Statements.Continuation

/-!
# The bound on shells at real positions

An eigenvector of energy `-½D²` that decays at every rate below `D` in all electrons together decays
at the rate `D` up to the factor `e^{C ρ^{1/3}}` on the shell of radius `ρ` (`ShellBound`).
-/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-- **The bound on shells.** Under the hypotheses of `FastContinuation`, the eigenvector has the
bound `IsFastContinuation.bound_zero` with one constant for all spins. -/
def ShellBound : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n : ℕ) (E D : ℝ) (Ψ : Spins n → Config n → ℂ),
    2 ≤ n → IsLocalizedEigenvector mol E Ψ → 0 < D → E = -(1 / 2) * D ^ 2 →
    (∀ t < D, ∀ σ, MemLp (fun x => Real.exp (t * ‖x‖) • Ψ σ x) 2 volume) →
    ∃ C ≥ 1, ∀ σ, ∀ ρ ≥ 1, eLpNorm (fun x => Real.exp (D * ‖x‖) • Ψ σ x) 2
      (volume.restrict {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ}) ≤
        ENNReal.ofReal (Real.exp (C * ρ ^ (1 / 3 : ℝ)))

end MolecularGround
