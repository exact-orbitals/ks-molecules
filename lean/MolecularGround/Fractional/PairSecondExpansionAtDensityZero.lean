module

public import MolecularGround.Fractional.TerminalOneElectronSolution
public import MolecularGround.Fractional.PairInitialDecayRate
public import MolecularGround.Analysis.OneElectronWeightedConfig
public import MolecularGround.Analysis.PairDoubleCoefficients

/-! The concrete second expansion in the terminal two-electron branch. -/

open MeasureTheory

public section

namespace MolecularGround.Fractional

open PairConeInitial

variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- A rebased pair admits its second expansion using only escape exclusion
for a localized pair that vanishes at the origin. -/
theorem pair_exists_secondExpansion_of_pairZero {A : PairConeInitial mol D L C}
    (B : EvaluationBasis A) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (hmol : 0 < mol.numNuclei) (complete : NoCompleteEscapeAtPairZero) :
    ∃ (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C) (slow : Slowest A W),
      Nonempty (SecondExpansion B W slow) := by
  classical
  choose W _ hwitness using B.exists_basisRate
  obtain ⟨_, d₀, hd₀, hd₀eq, hL₀, _, _⟩ :=
    pairInitial_weakest_level_of_pairZero A (W 0) complete hmol
  have hL₀' : L + d₀ ^ 2 / 2 < 0 := by linarith
  obtain ⟨slow⟩ := pairInitial_exists_slowest_of_pairZero A W complete
    (oneElectronLevels localCompactness) hmol
    (B.strict_record_level hC hm W hwitness coneExpansion_for_terminal hd₀ hd₀eq hL₀')
  exact ⟨W, slow,
    B.exists_secondExpansion hC hm W hwitness coneExpansion_for_terminal hd₀ hd₀eq hL₀' slow⟩

/-- A terminal escape leaving two electrons produces the actual second
expansion at the globally weakest coefficient rate. -/
theorem exists_secondExpansion_of_twoStayAtZero {n : ℕ} {E : ℝ}
    {Ψ : Spins n → Config n → ℂ} {e : Division n m 2}
    (hmol : 0 < mol.numNuclei) (complete : NoCompleteEscapeAtPairZero)
    (h : IsLocalizedEigenvector mol E Ψ) (hz : VanishesAt 0 Ψ) (he : IsEscape Ψ e D C) :
    ∃ (A : PairConeInitial mol D (E + 1 / 2 * D ^ 2) C) (B : EvaluationBasis A)
      (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C) (slow : Slowest A W),
      Nonempty (SecondExpansion B W slow) := by
  obtain ⟨A⟩ := exists_pairConeInitial (escapeExists weightedIdentity) ionAtInfinity_for_descent
    coneExpansion_for_terminal h hz he
  obtain ⟨A', hA', hre⟩ := A.exists_rebase he.cone
  obtain ⟨B⟩ := EvaluationBasis.exists_of_evaluations (A := A') (by
    intro j a
    obtain ⟨l, X, hX, heq, hd⟩ := hA' j a
    exact ⟨l, X, hX, heq.trans (hre j l X hX).symm, hd⟩)
  obtain ⟨W, slow, hsecond⟩ :=
    pair_exists_secondExpansion_of_pairZero B he.cone he.leaving_pos hmol complete
  exact ⟨A', B, W, slow, hsecond⟩

/-- A nonzero leading double coefficient gives a bound one-electron state
whose continuous representative vanishes at the origin. -/
theorem secondExpansion_exists_boundState_zero {A : PairConeInitial mol D L C}
    {B : EvaluationBasis A} {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C}
    {slow : Slowest A W} (second : SecondExpansion B W slow) :
    ∃ u, IsBoundState mol (L + 1 / 2 * slow.rate ^ 2) u ∧ u 0 = 0 := by
  obtain ⟨⟨j, a⟩, hj, U, hU, hne⟩ := second.nonzero
  change j = slow.index at hj
  subst j
  let a' : Fin (A.F (slow.index + 0)).size := by simpa using a
  have heq : second.doubleCoeff 0 0 0 (B.logarithm _ a') (B.direction _ a') U =
      (second.F ⟨slow.index, a⟩ slow.index).value 0 U := by
    funext y
    simpa [a'] using second.doubleCoeff_at_selected 0 0 a' 0 U y
  have hz := second.doubleCoeff_vanishes 0 0 0 (B.logarithm _ a') (B.direction _ a') U
  rw [heq] at hz
  obtain ⟨u, hu, hae⟩ := (second.leading ⟨slow.index, a⟩ rfl U hU).1.to_boundState hne
  exact ⟨u, hu, hz.oneConfig_zero hu.continuous hae hu.memLp⟩

/-- The remaining analytic input extends a second expansion all the way to a
single-electron formal solution. -/
def PairSecondExpansionGivesSingleSolution : Prop :=
  ∀ {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
    {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
    {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W},
    SecondExpansion B W slow → 0 < D → IsDirectionCone C → 1 ≤ m →
    HasSingleSolution mol (L + 1 / 2 * slow.rate ^ 2)

/-- The exact terminal producer follows from the checked second expansion
and its remaining continuation input. -/
theorem singleFromTwo_of_secondExpansionContinuation (complete : NoCompleteEscapeAtPairZero)
    (continuation : PairSecondExpansionGivesSingleSolution) : SingleFromTwo := by
  intro mol hmol n m E D Ψ e C h hz he
  obtain ⟨A, B, W, slow, ⟨second⟩⟩ := exists_secondExpansion_of_twoStayAtZero hmol complete h hz he
  exact ⟨_, slow.level_neg, continuation second he.rate_pos he.cone he.leaving_pos⟩

end MolecularGround.Fractional
