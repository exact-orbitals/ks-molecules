module

public import MolecularGround.MainTheorems
public meta import Lean.Elab.Command

/-!
A check of the removal of electrons on the ground states of a molecule with `n + 1` electrons below
its ionization threshold.

* `one_removal`: a ground state exists and has escape data. The electrons left behind form a
  localized eigenvector, and every zero stays.
* `two_removals`: the eigenvector that the first removal leaves goes into the second one as it is.
* `all_removals`: electrons can be removed until none is left. At rates `D₁, D₂, …` the energy of
  the ground state is `-½ (D₁² + D₂² + …)`.
* `last_removal`: a zero of a ground state of at least three electrons moves down to a localized
  eigenvector from which all electrons but one or two leave.

Run it in this folder with `lake env lean scripts/check_removal.lean`.
-/

open MolecularGround MeasureTheory

namespace Removal

/-- Some electrons leave `Ψ` at the rate `D`. The other `q` electrons are left in the localized
eigenvector `w`, which has every zero of `Ψ`. -/
structure Removes (mol : Molecule) {n q : ℕ} (E D : ℝ) (Ψ : Spins n → Config n → ℂ)
    (w : Spins q → Config q → ℂ) : Prop where
  before : IsLocalizedEigenvector mol E Ψ
  escape : ∃ (m : ℕ) (e : Division n m q) (𝒞 : Set (Config m)), IsEscape Ψ e D 𝒞
  after : IsLocalizedEigenvector mol (E + 1 / 2 * D ^ 2) w
  zero : ∀ p, VanishesAt p Ψ → VanishesAt p w

variable {mol : Molecule} {n q : ℕ} {E D : ℝ} {Ψ : Spins n → Config n → ℂ}
  {w : Spins q → Config q → ℂ}

lemma Removes.rate_pos (h : Removes mol E D Ψ w) : 0 < D :=
  let ⟨_, _, _, h⟩ := h.escape
  h.rate_pos

lemma Removes.lt (h : Removes mol E D Ψ w) : q < n := by
  obtain ⟨m, e, 𝒞, he⟩ := h.escape
  have h1 : m + q = n := by simpa using Fintype.card_congr e
  have := he.leaving_pos
  omega

/-- Electrons can be removed from every localized eigenvector of at least one electron. -/
theorem exists_removes (hn : 1 ≤ n) (h : IsLocalizedEigenvector mol E Ψ) :
    ∃ (q : ℕ) (D : ℝ) (w : Spins q → Config q → ℂ), Removes mol E D Ψ w := by
  obtain ⟨m, q, e, D, 𝒞, he⟩ := escapeExists weightedIdentity mol n E Ψ hn h
  obtain ⟨w, hw, hz⟩ := ionAtInfinity (stayingEstimate weightedIdentity)
    (slowVariation weightedIdentity) localCompactness mol n m q E D Ψ e 𝒞 h he
  exact ⟨q, D, w, h, ⟨m, e, 𝒞, he⟩, hw, hz⟩

/-- **One removal from a ground state.** -/
theorem one_removal (mol : Molecule) (n : ℕ)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ s : State mol (n + 1), s.IsGround ∧
      ∃ (q : ℕ) (D : ℝ) (w : Spins q → Config q → ℂ), Removes mol s.energy D s.ψ w := by
  obtain ⟨⟨s, hs⟩, -, hloc, -⟩ := binding localCompactness mol n h
  exact ⟨s, hs, exists_removes n.succ_pos (hloc s hs)⟩

/-- **Two removals from a ground state.** -/
theorem two_removals (s : State mol (n + 1)) (hs : s.IsGround)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ (q : ℕ) (D : ℝ) (w : Spins q → Config q → ℂ), Removes mol s.energy D s.ψ w ∧
      (1 ≤ q → ∃ (q' : ℕ) (D' : ℝ) (w' : Spins q' → Config q' → ℂ),
        Removes mol (s.energy + 1 / 2 * D ^ 2) D' w w' ∧
          ∀ p, VanishesAt p s.ψ → VanishesAt p w') := by
  obtain ⟨q, D, w, h1⟩ := exists_removes n.succ_pos
    ((binding localCompactness mol n h).2.2.1 s hs)
  refine ⟨q, D, w, h1, fun hq => ?_⟩
  obtain ⟨q', D', w', h2⟩ := exists_removes hq h1.after
  exact ⟨q', D', w', h2, fun p hp => h2.zero p (h1.zero p hp)⟩

/-- Removals one after another, at the given rates, until no electron is left. -/
inductive RemovesAll (mol : Molecule) :
    (n : ℕ) → ℝ → (Spins n → Config n → ℂ) → List ℝ → Prop
  | nil {E : ℝ} {Ψ : Spins 0 → Config 0 → ℂ} (h : IsLocalizedEigenvector mol E Ψ) :
      RemovesAll mol 0 E Ψ []
  | cons {n q : ℕ} {E D : ℝ} {Ψ : Spins n → Config n → ℂ} {w : Spins q → Config q → ℂ}
      {rates : List ℝ} (h : Removes mol E D Ψ w)
      (h' : RemovesAll mol q (E + 1 / 2 * D ^ 2) w rates) : RemovesAll mol n E Ψ (D :: rates)

lemma RemovesAll.energy_eq {rates : List ℝ} (h : RemovesAll mol n E Ψ rates) :
    E = -(1 / 2) * (rates.map (· ^ 2)).sum := by
  induction h with
  | nil h => simpa using h.energy_eq_zero
  | cons h h' ih =>
    rw [List.map_cons, List.sum_cons]
    linarith

lemma exists_removesAll (h : IsLocalizedEigenvector mol E Ψ) :
    ∃ rates, RemovesAll mol n E Ψ rates := by
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨[], .nil h⟩
    · obtain ⟨q, D, w, h1⟩ := exists_removes hn h
      obtain ⟨rates, h2⟩ := ih q h1.lt h1.after
      exact ⟨D :: rates, .cons h1 h2⟩

/-- **All electrons removed from a ground state.** -/
theorem all_removals (s : State mol (n + 1)) (hs : s.IsGround)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ rates, RemovesAll mol (n + 1) s.energy s.ψ rates ∧ rates ≠ [] ∧
      s.energy = -(1 / 2) * (rates.map (· ^ 2)).sum := by
  obtain ⟨rates, h1⟩ := exists_removesAll ((binding localCompactness mol n h).2.2.1 s hs)
  refine ⟨rates, h1, ?_, h1.energy_eq⟩
  rintro rfl
  cases h1

/-- **The last removal.** -/
theorem last_removal (hmol : 0 < mol.numNuclei) (hn : 3 ≤ n + 1)
    (s : State mol (n + 1)) (hs : s.IsGround)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) {p : R3} (hp : VanishesAt p s.ψ) :
    ∃ (n' q : ℕ) (E' D : ℝ) (Ψ' : Spins n' → Config n' → ℂ) (w : Spins q → Config q → ℂ),
      3 ≤ n' ∧ Removes mol E' D Ψ' w ∧ VanishesAt p Ψ' ∧ (q = 1 ∨ q = 2) := by
  have ion := ionAtInfinity (stayingEstimate weightedIdentity) (slowVariation weightedIdentity)
    localCompactness
  obtain ⟨n', m, q, E', D, Ψ', e, 𝒞, h3, h1, h2, he, hq⟩ :=
    descent (escapeExists weightedIdentity) ion (noCompleteEscape fastContinuation) mol hmol
      (n + 1) _ _ p hn ((binding localCompactness mol n h).2.2.1 s hs) hp
  obtain ⟨w, hw, hz⟩ := ion mol n' m q E' D Ψ' e 𝒞 h1 he
  exact ⟨n', q, E', D, Ψ', w, h3, ⟨h1, ⟨m, e, 𝒞, he⟩, hw, hz⟩, h2, hq⟩

end Removal

open Lean Elab Command in
run_cmd liftTermElabM do
  for t in [``Removal.one_removal, ``Removal.two_removals, ``Removal.all_removals,
      ``Removal.last_removal] do
    let axioms ← collectAxioms t
    logInfo m!"{t} uses the axioms {axioms.toList}"
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{t} uses the axiom {a}"
