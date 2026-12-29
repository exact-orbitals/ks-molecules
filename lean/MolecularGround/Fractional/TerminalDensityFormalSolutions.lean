module

public import MolecularGround.Fractional.DensityDescentFromEscape
public import MolecularGround.Proofs.GroupFromOne

/-! The terminal one- and two-electron branches of density positivity. -/

open MeasureTheory

public section

namespace MolecularGround.Fractional

/-- The exact two-electron terminal output consumed by
`ZeroGivesFormalSolution`. Either formal solution is sufficient. -/
def TwoStayGivesFormalSolution : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n m : ℕ) (E D : ℝ) (Ψ : Spins n → Config n → ℂ)
    (e : Division n m 2) (C : Set (Config m)),
    3 ≤ n → IsLocalizedEigenvector mol E Ψ → VanishesAt 0 Ψ → IsEscape Ψ e D C →
    ∃ b < 0, HasGroupSolution mol b ∨ HasSingleSolution mol b

/-- The published single-electron solution is sufficient for the exact
terminal two-electron interface. -/
theorem twoStayGivesFormalSolution_of_singleFromTwo (single : SingleFromTwo) :
    TwoStayGivesFormalSolution := by
  intro mol hmol n m E D Ψ e C _ h hz he
  obtain ⟨b, hb, hs⟩ := single mol hmol n m E D Ψ e C h hz he
  exact ⟨b, hb, .inr hs⟩

/-- The one-electron terminal branch follows from the pinned group producer.
The remaining cone expansion is common to both pinned terminal proofs. -/
theorem groupFromOne_of_coneExpansion (expand : ConeExpansion) : GroupFromOne :=
  groupFromOne (escapeExists weightedIdentity) ionAtInfinity_for_descent expand

/-- The cone expansion and the exact two-electron terminal output give the
provider proposition used by the existing real-mean Fock theorem. -/
theorem zeroGivesFormalSolution_of_twoStay (expand : ConeExpansion)
    (two : TwoStayGivesFormalSolution) : ZeroGivesFormalSolution := by
  intro mol hmol n m q E D Ψ e C hn h hz he hq
  have hcard : m + q = n := by simpa using Fintype.card_congr e
  rcases hq with rfl | rfl
  · obtain ⟨b, hb, hs⟩ := groupFromOne_of_coneExpansion expand mol hmol n m E D Ψ e C
      (by omega) h hz he
    exact ⟨b, hb, .inl hs⟩
  · exact two mol hmol n m E D Ψ e C hn h hz he

/-- Once the one-electron branch is supplied, the remaining formal-solution
obligation is exactly the two-electron branch. -/
theorem zeroGivesFormalSolution_iff_twoStay (expand : ConeExpansion) :
    ZeroGivesFormalSolution ↔ TwoStayGivesFormalSolution := by
  refine ⟨?_, zeroGivesFormalSolution_of_twoStay expand⟩
  intro formal mol hmol n m E D Ψ e C hn h hz he
  exact formal mol hmol n m 2 E D Ψ e C hn h hz he (.inr rfl)

/-- For a recentered molecule with a nucleus away from zero, the two-electron
branch is used only to exclude a zero of the terminal wave. -/
def TwoStayNoZeroAway : Prop :=
  ∀ (mol : Molecule), (∃ a, mol.position a ≠ 0) → ∀ (n m : ℕ) (E D : ℝ)
    (Ψ : Spins n → Config n → ℂ) (e : Division n m 2) (C : Set (Config m)),
    3 ≤ n → IsLocalizedEigenvector mol E Ψ → IsEscape Ψ e D C → ¬ VanishesAt 0 Ψ

/-- The group branch only requires exclusion of group solutions. -/
def NoGroupSolutionAway : Prop :=
  ∀ (mol : Molecule), (∃ a, mol.position a ≠ 0) → ∀ b < 0, ¬ HasGroupSolution mol b

theorem noGroupSolutionAway_of_noFormalSolution (none : NoFormalSolution) : NoGroupSolutionAway :=
  fun mol haway b hb => (none mol haway b hb).1

theorem twoStayNoZeroAway_of_formal (two : TwoStayGivesFormalSolution) (none : NoFormalSolution) :
    TwoStayNoZeroAway := by
  intro mol haway n m E D Ψ e C hn h he hz
  obtain ⟨a, ha⟩ := haway
  obtain ⟨b, hb, hs⟩ := two mol a.pos n m E D Ψ e C hn h hz he
  have hc := none mol ⟨a, ha⟩ b hb
  exact hs.elim hc.1 hc.2

/-- A terminal wave on a recentered molecule cannot vanish at the origin if
both of its possible remainder counts have been excluded. -/
def TerminalNoZeroAway : Prop :=
  ∀ (mol : Molecule), (∃ a, mol.position a ≠ 0) → ∀ (n m q : ℕ) (E D : ℝ)
    (Ψ : Spins n → Config n → ℂ) (e : Division n m q) (C : Set (Config m)),
    3 ≤ n → IsLocalizedEigenvector mol E Ψ → IsEscape Ψ e D C →
    (q = 1 ∨ q = 2) → ¬ VanishesAt 0 Ψ

theorem terminalNoZeroAway_of_group_and_two (group : GroupFromOne)
    (noGroup : NoGroupSolutionAway) (noTwo : TwoStayNoZeroAway) : TerminalNoZeroAway := by
  intro mol haway n m q E D Ψ e C hn h he hq hz
  have hcard : m + q = n := by simpa using Fintype.card_congr e
  rcases hq with rfl | rfl
  · obtain ⟨a, ha⟩ := haway
    obtain ⟨b, hb, hs⟩ := group mol a.pos n m E D Ψ e C (by omega) h hz he
    exact noGroup mol ⟨a, ha⟩ b hb hs
  · exact noTwo mol haway n m E D Ψ e C hn h he hz

/-- At fixed sector count the terminal contradiction, only for molecules with
an off-origin nucleus, suffices to make the existing regular representative
positive. -/
theorem exists_positive_representative_of_terminal (terminal : TerminalNoZeroAway)
    (descent : Descent) {mol : Molecule} {n : ℕ}
    (hbind : groundEnergy mol (n + 1) < groundEnergy mol n) {ρ : R3 → ℝ}
    (hρ : IsGroundDensity mol (n + 1) ρ) :
    ∃ r, r =ᵐ[volume] ρ ∧ IsRegularDensity mol (n + 1) r ∧ ∀ x, 0 < r x := by
  obtain ⟨r, hae, hreg⟩ := groundDensityRegular mol n hbind ρ hρ
  refine ⟨r, hae, hreg, fun p => (hreg.nonneg p).lt_of_ne fun hp => ?_⟩
  obtain ⟨w, s, hw, hsum, hs, -, hA⟩ := hρ
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
    by_contra! h0
    obtain rfl : w = fun _ => 0 := funext fun k => le_antisymm (h0 k) (hw k)
    exact zero_ne_one (hasSum_zero.unique hsum)
  have hz : VanishesAt p (s k).ψ := by
    refine vanishesAt_of_density_eq_zero hw (fun A hm => ?_) hreg.locallyLipschitz.continuous
      hp.symm hk
    rw [setIntegral_congr_ae hm (hae.mono fun _ hx _ => hx)]
    exact hA A hm
  have hcases : ¬ (n + 1 ≤ 2 ∨ ∀ a, mol.position a = p) := fun hc =>
    noZeroInSmallCases_of_variationalEnergy mol n hbind (s k) (hs k) p hc hz
  push Not at hcases
  obtain ⟨hn, a, ha⟩ := hcases
  have hloc := (((binding localCompactness) mol n hbind).2.2.1 (s k) (hs k)).recenter p
  obtain ⟨n', m, q, E', D, Ψ, e, C, hn', hloc', hz', he, hq⟩ :=
    descent (mol.recenter p) a.pos (n + 1) _ _ 0 hn hloc hz.recenter
  exact terminal (mol.recenter p) ⟨a, sub_ne_zero.2 ha⟩ n' m q E' D Ψ e C hn' hloc' he hq hz'

/-- The original real-mean Fock headline follows with the narrowed
terminal two-electron formal output. -/
theorem normal_fock_physical_representation_of_twoStay
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} {Γ : FockEnsemble}
    (hN : 0 < N) (hZ : N ≤ totalCharge mol) (escape : ExistsPartialEscapeAtZero)
    (expand : ConeExpansion) (two : TwoStayGivesFormalSolution) (none : NoFormalSolution)
    (ground : Γ.IsGround mol N) (density : Γ.HasDensity ρ) : NormalFockStationaryTarget mol N ρ :=
  normal_fock_physical_representation_of_partialEscapeAtZero hN hZ escape
    (zeroGivesFormalSolution_of_twoStay expand two) none ground density

end MolecularGround.Fractional
