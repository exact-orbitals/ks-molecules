module

public import MolecularGround.Fractional.GroundTransfer

/-!
# Exact values of finite localized traces
-/

open MeasureTheory

public section

namespace MolecularGround.Fractional

theorem extendedTrace_ne_bot_of_unique {P : ℝ → Prop}
    (huniq : ∀ E F, P E → P F → E = F) : extendedTrace P ≠ ⊥ := by
  by_cases h : ∃ E, P E
  · obtain ⟨E, hE⟩ := h
    rw [extendedTrace_eq_of_unique hE (fun F hF => huniq F E hF hE)]
    exact (EReal.bot_lt_coe E).ne'
  · have ht : extendedTrace P = ⊤ := by
      unfold extendedTrace
      exact iInf_eq_top.2 fun E => (h ⟨E.1, E.2⟩).elim
    rw [ht]
    exact top_ne_bot

namespace DensityMatrix

variable {𝕜 : Type} [RCLike 𝕜] {N : ℝ} {X : DensityMatrix 𝕜 N}

/-- Occupied weak gradients fix the localized kinetic trace, even when the
uncut orbitals have no finite global kinetic energy. -/
theorem localizedKineticTrace_eq {χ : R3 → ℝ}
    {g : ℕ → Fin 3 → R3 → 𝕜} {T : ℝ}
    (hg : ∀ i, X.occupation i ≠ 0 → HasH1Gradient (fun x => χ x • X.orbital i x) (g i))
    (hT : HasSum (fun i => X.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T) :
    X.localizedKineticTrace χ = (T : EReal) := by
  refine extendedTrace_eq_of_unique ⟨g, hg, hT⟩ ?_
  intro U hU
  obtain ⟨k, hk, hU⟩ := hU
  refine (hU.congr_fun fun i => ?_).unique hT
  by_cases hi : X.occupation i = 0
  · simp [hi]
  · congr 2
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 ((hk i hi).gradient_ae_eq (hg i hi) .rfl)] with x hx
    simp only [hx]

theorem kineticTrace_ne_bot :
    extendedTrace X.HasKineticEnergy ≠ ⊥ :=
  extendedTrace_ne_bot_of_unique fun _ _ => hasKineticEnergy_unique

end DensityMatrix

theorem real_formTrace_ne_bot {N : ℝ} {X : DensityMatrix ℝ N} {w : R3 → ℝ}
    (hw : InClosableClass ℝ w) : extendedTrace (X.HasEnergy w) ≠ ⊥ :=
  extendedTrace_ne_bot_of_unique fun _ _ => DensityMatrix.hasEnergy_unique hw

end MolecularGround.Fractional
