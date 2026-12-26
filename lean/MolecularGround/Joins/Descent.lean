module

public import MolecularGround.Statements.Density
public import MolecularGround.Statements.Removal

/-!
# Removing electrons until one or two are left
-/

open MeasureTheory

public section

namespace MolecularGround

/-- A localized eigenvector of no electrons has the energy zero. -/
lemma IsLocalizedEigenvector.energy_eq_zero {mol : Molecule} {E : ℝ} {Ψ : Spins 0 → Config 0 → ℂ}
    (h : IsLocalizedEigenvector mol E Ψ) : E = 0 := by
  obtain ⟨σ, hσ⟩ := h.ne_zero
  have h1 := (h.solution σ).equation (fun _ => 1)
    ⟨contDiff_const, HasCompactSupport.of_compactSpace _⟩
  have h2 : ∀ x : Config 0, mol.hamiltonian (fun _ => 1) x = 0 := fun x => by
    simp [Molecule.hamiltonian, Molecule.coulombEnergy,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 0 × Fin 3) ℝ)]
  by_contra hE
  simp only [h2, zero_sub, mul_one, smul_eq_zero, neg_eq_zero, hE, false_or, integral_unique] at h1
  refine hσ ?_
  rcases h1 with h1 | h1
  · rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h1
    rw [Filter.EventuallyEq, h1, ae_zero]
    exact Filter.eventually_bot
  · exact ae_of_all _ fun x => (congrArg (Ψ σ) (Subsingleton.elim x _)).trans h1

/-- The energy of a localized eigenvector of at least one electron is negative. -/
theorem IsLocalizedEigenvector.energy_neg (escape : EscapeExists) (ion : IonAtInfinity)
    {mol : Molecule} {n : ℕ} {E : ℝ} {Ψ : Spins n → Config n → ℂ} (hn : 1 ≤ n)
    (h : IsLocalizedEigenvector mol E Ψ) : E < 0 := by
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    obtain ⟨m, q, e, D, 𝒞, he⟩ := escape mol n E Ψ hn h
    obtain ⟨w, hw, -⟩ := ion mol n m q E D Ψ e 𝒞 h he
    have hcard : m + q = n := by simpa using Fintype.card_congr e
    have hm := he.leaving_pos
    have hD : 0 < 1 / 2 * D ^ 2 := by have := he.rate_pos; positivity
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · linarith [hw.energy_eq_zero]
    · linarith [ih q (by omega) hq hw]

/-- Electrons can be removed until one or two are left, and every zero stays. -/
theorem descent (escape : EscapeExists) (ion : IonAtInfinity) (complete : NoCompleteEscape) :
    Descent := by
  intro mol hmol n E Ψ p hn h hp
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    obtain ⟨m, q, e, D, 𝒞, he⟩ := escape mol n E Ψ (by omega) h
    have hcard : m + q = n := by simpa using Fintype.card_congr e
    have hm := he.leaving_pos
    have hq : q ≠ 0 := by
      rintro rfl
      exact complete mol hmol n m E D Ψ e 𝒞 (by omega) h he
    by_cases hq3 : 3 ≤ q
    · obtain ⟨w, hw, hz⟩ := ion mol n m q E D Ψ e 𝒞 h he
      exact ih q (by omega) _ w hq3 hw (hz p hp)
    · exact ⟨n, m, q, E, D, Ψ, e, 𝒞, hn, h, hp, he, by omega⟩

end MolecularGround
