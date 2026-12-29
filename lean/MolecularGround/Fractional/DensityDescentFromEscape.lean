module

public import MolecularGround.Fractional.PhysicalRepresentationFromPositivity
public import MolecularGround.Joins.Descent
public import MolecularGround.Proofs.WeightedIdentity
public import MolecularGround.Proofs.EscapeExists
public import MolecularGround.Proofs.StayingEstimate
public import MolecularGround.Proofs.SlowVariation
public import MolecularGround.Proofs.IonAtInfinity

/-! The exact escape and ion producers needed for descent, independent of the
continuum and formal-solution analyses. -/

open MeasureTheory

public section

namespace MolecularGround.Fractional

/-- At a zero of a localized state with at least three electrons, it
suffices to find one escape leaving a positive number of electrons. -/
def ExistsPartialEscapeAtZero : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n : ℕ) (E : ℝ)
    (Ψ : Spins n → Config n → ℂ) (p : R3),
    3 ≤ n → IsLocalizedEigenvector mol E Ψ → VanishesAt p Ψ →
    ∃ (m q : ℕ) (e : Division n m q) (D : ℝ) (C : Set (Config m)),
      0 < q ∧ IsEscape Ψ e D C

/-- The pinned weighted estimates give the ion producer without the
complete-escape or continuum proofs. -/
theorem ionAtInfinity_for_descent : IonAtInfinity :=
  ionAtInfinity (stayingEstimate weightedIdentity) (slowVariation weightedIdentity) localCompactness

/-- Positivity of the number of electrons left behind is equivalent to
strict negativity of the ion energy. In the vacuum the ion energy is zero. -/
theorem positiveRemainder_iff_ionEnergy_negative
    {mol : Molecule} {n m q : ℕ} {E D : ℝ} {Ψ : Spins n → Config n → ℂ}
    {e : Division n m q} {C : Set (Config m)}
    (h : IsLocalizedEigenvector mol E Ψ) (he : IsEscape Ψ e D C) :
    0 < q ↔ E + 1 / 2 * D ^ 2 < 0 := by
  obtain ⟨w, hw, _⟩ := ionAtInfinity_for_descent mol n m q E D Ψ e C h he
  constructor
  · intro hq
    exact hw.energy_neg (escapeExists weightedIdentity) ionAtInfinity_for_descent hq
  · intro hE
    exact Nat.pos_of_ne_zero fun hq => by
      subst q
      exact hE.ne hw.energy_eq_zero

private theorem escape_rate_le {n m q m' q' : ℕ} {Ψ : Spins n → Config n → ℂ}
    {e : Division n m q} {e' : Division n m' q'} {D D' : ℝ}
    {C : Set (Config m)} {C' : Set (Config m')}
    (he : IsEscape Ψ e D C) (he' : IsEscape Ψ e' D' C') : D' ≤ D := by
  by_contra! hlt
  let t := (D + D') / 2
  have ht : D < t := by dsimp [t]; linarith
  have ht' : t < D' := by dsimp [t]; linarith
  have ht₀ : 0 ≤ t := (he.rate_pos.trans ht).le
  have hcard : m + q = n := by simpa using Fintype.card_congr e
  let j : Fin n := ⟨0, by have := he.leaving_pos; omega⟩
  obtain ⟨σ, hbad⟩ := he.rate_above t ht j
  refine hbad ((he'.rate_below t ht' σ).of_le ?_ (MeasureTheory.ae_of_all _ fun x => ?_))
  · have hΨ : MemLp (Ψ σ) 2 volume := by
      simpa using he.rate_below 0 he.rate_pos σ
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_pos j).norm)).aestronglyMeasurable.smul
      hΨ.aestronglyMeasurable
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_pos_le x j) ht₀)) (norm_nonneg _)

/-- Every escape of the same localized wave has the same exponential rate. -/
theorem escape_rate_unique {n m q m' q' : ℕ} {Ψ : Spins n → Config n → ℂ}
    {e : Division n m q} {e' : Division n m' q'} {D D' : ℝ}
    {C : Set (Config m)} {C' : Set (Config m')}
    (he : IsEscape Ψ e D C) (he' : IsEscape Ψ e' D' C') : D = D' :=
  le_antisymm (escape_rate_le he' he) (escape_rate_le he he')

/-- An equivalent scalar formulation of the missing escape input. -/
def ExistsStrictEscapeEnergyAtZero : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n : ℕ) (E : ℝ)
    (Ψ : Spins n → Config n → ℂ) (p : R3),
    3 ≤ n → IsLocalizedEigenvector mol E Ψ → VanishesAt p Ψ →
    ∃ (m q : ℕ) (e : Division n m q) (D : ℝ) (C : Set (Config m)),
      E + 1 / 2 * D ^ 2 < 0 ∧ IsEscape Ψ e D C

theorem existsPartialEscapeAtZero_iff_strictEnergy :
    ExistsPartialEscapeAtZero ↔ ExistsStrictEscapeEnergyAtZero := by
  constructor
  · intro escape mol hmol n E Ψ p hn h hp
    obtain ⟨m, q, e, D, C, hq, he⟩ := escape mol hmol n E Ψ p hn h hp
    exact ⟨m, q, e, D, C, (positiveRemainder_iff_ionEnergy_negative h he).1 hq, he⟩
  · intro escape mol hmol n E Ψ p hn h hp
    obtain ⟨m, q, e, D, C, hE, he⟩ := escape mol hmol n E Ψ p hn h hp
    exact ⟨m, q, e, D, C, (positiveRemainder_iff_ionEnergy_negative h he).2 hE, he⟩

/-- The established escape producer supplies the partial escape at a zero
whenever complete escape has been excluded. -/
theorem existsPartialEscapeAtZero_of_noCompleteEscape (complete : NoCompleteEscape) :
    ExistsPartialEscapeAtZero := by
  intro mol hmol n E Ψ p hn h _
  obtain ⟨m, q, e, D, C, he⟩ := escapeExists weightedIdentity mol n E Ψ (by omega) h
  refine ⟨m, q, e, D, C, Nat.pos_of_ne_zero fun hq => ?_, he⟩
  subst q
  exact complete mol hmol n m E D Ψ e C (by omega) h he

/-- On precisely the states that can occur in descent, excluding complete
escape is equivalent to finding one partial escape. -/
theorem existsPartialEscapeAtZero_iff_no_complete_at_zero :
    ExistsPartialEscapeAtZero ↔
      ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n m : ℕ) (E D : ℝ)
        (Ψ : Spins n → Config n → ℂ) (p : R3)
        (e : Division n m 0) (C : Set (Config m)),
        3 ≤ n → IsLocalizedEigenvector mol E Ψ → VanishesAt p Ψ → ¬ IsEscape Ψ e D C := by
  constructor
  · intro hpartial mol hmol n m E D Ψ p e C hn h hp he
    obtain ⟨m', q', e', D', C', hq', he'⟩ := hpartial mol hmol n E Ψ p hn h hp
    have hrate := escape_rate_unique he' he
    have hpositive := (positiveRemainder_iff_ionEnergy_negative h he').1 hq'
    have hzero : ¬ E + 1 / 2 * D ^ 2 < 0 := fun hx =>
      (Nat.lt_irrefl 0) ((positiveRemainder_iff_ionEnergy_negative h he).2 hx)
    exact hzero (hrate ▸ hpositive)
  · intro complete mol hmol n E Ψ p hn h hp
    obtain ⟨m, q, e, D, C, he⟩ := escapeExists weightedIdentity mol n E Ψ (by omega) h
    refine ⟨m, q, e, D, C, Nat.pos_of_ne_zero fun hq => ?_, he⟩
    subst q
    exact complete mol hmol n m E D Ψ p e C hn h hp he

/-- Descent only uses the existence of one partial escape at each successive
zero. Its smaller state is produced by the pinned ion theorem. -/
theorem descent_of_existsPartialEscapeAtZero (escape : ExistsPartialEscapeAtZero) : Descent := by
  intro mol hmol n E Ψ p hn h hp
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    obtain ⟨m, q, e, D, C, hq, he⟩ := escape mol hmol n E Ψ p hn h hp
    have hcard : m + q = n := by simpa using Fintype.card_congr e
    have hm := he.leaving_pos
    by_cases hq3 : 3 ≤ q
    · obtain ⟨w, hw, hz⟩ := ionAtInfinity_for_descent mol n m q E D Ψ e C h he
      exact ih q (by omega) _ w hq3 hw (hz p hp)
    · exact ⟨n, m, q, E, D, Ψ, e, C, hn, h, hp, he, by omega⟩

/-- The exact descent proposition follows from the sole remaining
complete-escape producer. -/
theorem descent_of_noCompleteEscape (complete : NoCompleteEscape) : Descent :=
  descent_of_existsPartialEscapeAtZero (existsPartialEscapeAtZero_of_noCompleteEscape complete)

/-- Stationary normal Fock representation using the partial escape input
at density zeros and the two formal-solution inputs. -/
theorem normal_fock_physical_representation_of_partialEscapeAtZero
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} {Γ : FockEnsemble}
    (hN : 0 < N) (hZ : N ≤ totalCharge mol)
    (escape : ExistsPartialEscapeAtZero) (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) :
    NormalFockStationaryTarget mol N ρ :=
  normal_fock_physical_representation_of_threePositivityInputs hN hZ
    (descent_of_existsPartialEscapeAtZero escape) formal none ground density

end MolecularGround.Fractional
