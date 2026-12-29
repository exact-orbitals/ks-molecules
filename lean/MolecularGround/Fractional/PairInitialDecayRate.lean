module

public import MolecularGround.Fractional.PairEscapeAtDensityZero
public import MolecularGround.Analysis.PairConeRebase
public import MolecularGround.Analysis.PairRecordMinimum

/-! The first pair coefficient inherits the terminal zero at every
evaluation, so the restricted pair-level producer applies. -/

open MeasureTheory
open scoped ENNReal

public section

namespace MolecularGround.Fractional

variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- Each nonzero evaluation of the leading pair coefficient has a marginal
rate set by a negative one-electron level. -/
theorem pairInitial_level_of_pairZero (A : PairConeInitial mol D L C)
    (complete : NoCompleteEscapeAtPairZero) (hmol : 0 < mol.numNuclei)
    {X : Config m} (hX : X ∈ C) (hne : ¬ (A.F 0).value 0 X =ᵐ[volume] 0) :
    ∃ d > 0, marginalRate ((A.F 0).value 0 X) = ENNReal.ofReal d ∧
      L + 1 / 2 * d ^ 2 < 0 ∧ ∃ u, IsBoundState mol (L + 1 / 2 * d ^ 2) u :=
  pair_level_at_rate_of_pairZero complete hmol (A.first_localized X hX) hne
    A.phase_norm (A.value_exchange 0 0 X) (A.value_vanishes 0 0 X)

/-- The weakest rate of the leading pair coefficient is finite and attained
at a negative one-electron level under the restricted pair escape premise. -/
theorem pairInitial_weakest_level_of_pairZero (A : PairConeInitial mol D L C)
    (W : LogCoefficient.WeakestRate (A.F 0) C)
    (complete : NoCompleteEscapeAtPairZero) (hmol : 0 < mol.numNuclei) :
    W.d ≠ ⊤ ∧ ∃ d > 0, W.d = ENNReal.ofReal d ∧
      L + 1 / 2 * d ^ 2 < 0 ∧ ∃ u, IsBoundState mol (L + 1 / 2 * d ^ 2) u := by
  obtain ⟨X, hX, hne⟩ := A.first_nonzero
  obtain ⟨d, hd, hr, -, -, -⟩ := pairInitial_level_of_pairZero A complete hmol hX hne
  have hle := W.le_marginalRate (l := 0) hX
  rw [hr] at hle
  have hfinite : W.d ≠ ⊤ := fun heq => by
    rw [heq] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
  obtain ⟨l, Y, hY, hne', hrate⟩ := W.witness hfinite
  rw [A.first_logfree Y hY l] at hne' hrate
  obtain ⟨d', hd', hr', hL', u', hu'⟩ := pairInitial_level_of_pairZero A complete hmol hY hne'
  exact ⟨hfinite, d', hd', hrate.symm.trans hr', hL', u', hu'⟩

/-- Once positive-order strict records come from one-electron levels, the
entire pair sequence attains its weakest rate at such a level. Only the
zero-order record uses the restricted pair escape premise. -/
theorem pairInitial_exists_slowest_of_pairZero (A : PairConeInitial mol D L C)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C)
    (complete : NoCompleteEscapeAtPairZero) (levels : OneElectronLevels)
    (hmol : 0 < mol.numNuclei)
    (strict_level : ∀ j > 0, (∀ i < j, (W j).d < (W i).d) →
      ∃ u, IsBoundState mol (L + 1 / 2 * ((W j).d.toReal) ^ 2) u) :
    Nonempty (PairConeInitial.Slowest A W) := by
  classical
  obtain ⟨_, d₀, hd₀, hd₀eq, hL₀, u₀, hu₀⟩ :=
    pairInitial_weakest_level_of_pairZero A (W 0) complete hmol
  let c := L + 1 / 2 * d₀ ^ 2
  have hrec (j : ℕ) (hj : ∀ i < j, (W j).d < (W i).d) :
      (W j).d ≠ ⊤ ∧ L + 1 / 2 * ((W j).d.toReal) ^ 2 ≤ c ∧
      ∃ u, IsBoundState mol (L + 1 / 2 * ((W j).d.toReal) ^ 2) u := by
    by_cases hj0 : j = 0
    · subst j
      rw [hd₀eq, ENNReal.toReal_ofReal hd₀.le]
      exact ⟨ENNReal.ofReal_ne_top, le_rfl, u₀, hu₀⟩
    · have hjpos := Nat.pos_of_ne_zero hj0
      have hlt := hj 0 hjpos
      have hfin := ne_top_of_lt hlt
      rw [hd₀eq] at hlt
      have hto := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hlt
      rw [ENNReal.toReal_ofReal hd₀.le] at hto
      refine ⟨hfin, ?_, strict_level j hjpos hj⟩
      dsimp [c]
      nlinarith [pow_le_pow_left₀ ENNReal.toReal_nonneg hto.le 2]
  obtain ⟨j, hj⟩ := exists_slowest_record_rate levels mol L c hL₀ (fun i => (W i).d) hrec
  have hex : ∃ j, ∀ i, (W j).d ≤ (W i).d := ⟨j, hj⟩
  let j₀ := Nat.find hex
  have hmin : ∀ i, (W j₀).d ≤ (W i).d := Nat.find_spec hex
  have hfirst (i : ℕ) (hi : i < j₀) : (W j₀).d < (W i).d := by
    refine lt_of_le_of_ne (hmin i) ?_
    intro he
    have hi' : ∀ k, (W i).d ≤ (W k).d := fun k => he ▸ hmin k
    exact (not_le_of_gt hi) (Nat.find_min' hex hi')
  obtain ⟨hfin, hL, u, hu⟩ := hrec j₀ hfirst
  let d := (W j₀).d.toReal
  have hd : 0 < d := ENNReal.toReal_pos (ne_of_gt (W j₀).positive) hfin
  exact ⟨⟨j₀, d, hd, (ENNReal.ofReal_toReal hfin).symm, hmin, hfirst, hL.trans_lt hL₀, u, hu⟩⟩

end MolecularGround.Fractional
