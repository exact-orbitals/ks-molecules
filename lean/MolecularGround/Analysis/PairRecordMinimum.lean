module
public import MolecularGround.Analysis.ConeWeakestRate
public import MolecularGround.Analysis.RecordRateMinimum
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- Least index at which the globally weakest marginal rate occurs. It is
strictly smaller than every preceding rate and corresponds to a negative level. -/
structure Slowest (A : PairConeInitial mol D L C)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C) where
  index : ℕ
  rate : ℝ
  rate_pos : 0 < rate
  rate_eq : (W index).d = ENNReal.ofReal rate
  all_rates : ∀ j, (W index).d ≤ (W j).d
  strict_before : ∀ j < index, (W index).d < (W j).d
  level_neg : L+1/2*rate^2 < 0
  level : ∃ u, IsBoundState mol (L+1/2*rate^2) u

/-- There are finitely many levels below a negative number, so the coefficients have a least rate,
and it is attained. At the order zero the level comes from the escape of one electron of the pair. -/
theorem exists_slowest (A : PairConeInitial mol D L C)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C)
    (escape : EscapeExists) (ion : IonAtInfinity) (complete : NoCompleteEscape)
    (levels : OneElectronLevels) (hmol : 0 < mol.numNuclei)
    (strict_level : ∀ j > 0, (∀ i < j, (W j).d < (W i).d) →
      ∃ u, IsBoundState mol (L+1/2*((W j).d.toReal)^2) u) :
    Nonempty (Slowest A W) := by
  classical
  obtain ⟨hfin,d₀,hd₀,hd₀eq,hL₀,u₀,hu₀⟩ :=
    A.weakest_initial_level (W 0) escape ion complete hmol
  let c := L+1/2*d₀^2
  have hrec (j : ℕ) (hj : ∀ i < j, (W j).d < (W i).d) :
      (W j).d ≠ ⊤ ∧ L+1/2*((W j).d.toReal)^2 ≤ c ∧
      ∃ u, IsBoundState mol (L+1/2*((W j).d.toReal)^2) u := by
    by_cases hj0 : j = 0
    · subst j
      rw [hd₀eq,ENNReal.toReal_ofReal hd₀.le]
      exact ⟨ENNReal.ofReal_ne_top,le_rfl,u₀,hu₀⟩
    · have hlt := hj 0 (Nat.pos_of_ne_zero hj0)
      have hfin' := ne_top_of_lt hlt
      rw [hd₀eq] at hlt
      have hto := (ENNReal.toReal_lt_toReal hfin' ENNReal.ofReal_ne_top).2 hlt
      rw [ENNReal.toReal_ofReal hd₀.le] at hto
      refine ⟨hfin',?_,strict_level j (Nat.pos_of_ne_zero hj0) hj⟩
      dsimp [c]
      nlinarith [pow_le_pow_left₀ ENNReal.toReal_nonneg hto.le 2]
  obtain ⟨j,hj⟩ := exists_slowest_record_rate levels mol L c hL₀ (fun i => (W i).d) hrec
  have hex : ∃ j, ∀ i, (W j).d ≤ (W i).d := ⟨j,hj⟩
  let j₀ := Nat.find hex
  have hmin : ∀ i, (W j₀).d ≤ (W i).d := Nat.find_spec hex
  have hfirst (i : ℕ) (hi : i < j₀) : (W j₀).d < (W i).d := by
    refine lt_of_le_of_ne (hmin i) ?_
    intro he
    have hi' : ∀ k, (W i).d ≤ (W k).d := fun k => he ▸ hmin k
    exact (not_le_of_gt hi) (Nat.find_min' hex hi')
  obtain ⟨hfin',hL',u,hu⟩ := hrec j₀ hfirst
  let d := (W j₀).d.toReal
  have hd : 0 < d := ENNReal.toReal_pos (ne_of_gt (W j₀).positive) hfin'
  exact ⟨⟨j₀,d,hd,(ENNReal.ofReal_toReal hfin').symm,hmin,hfirst,
    hL'.trans_lt hL₀,u,hu⟩⟩

end PairConeInitial
end MolecularGround
