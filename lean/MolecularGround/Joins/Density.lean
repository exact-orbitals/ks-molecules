module

public import MolecularGround.Statements.Density
public import MolecularGround.ZeroOfDensity
public import MolecularGround.Recenter

/-!
# Positivity of ground densities from the six statements of the density half
-/

open MeasureTheory

public section

namespace MolecularGround

/-- Below the ionization threshold every ground density has a representative that is regular and
positive at every point. -/
theorem exists_positive_representative (binding : Binding) (regular : GroundDensityRegular)
    (small : NoZeroInSmallCases) (descent : Descent) (formal : ZeroGivesFormalSolution)
    (none : NoFormalSolution) {mol : Molecule} {n : ℕ}
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) {ρ : R3 → ℝ}
    (hρ : IsGroundDensity mol (n + 1) ρ) :
    ∃ ρ', ρ' =ᵐ[volume] ρ ∧ IsRegularDensity mol (n + 1) ρ' ∧ ∀ x, 0 < ρ' x := by
  obtain ⟨ρ', hae, hreg⟩ := regular mol n h ρ hρ
  refine ⟨ρ', hae, hreg, fun p => (hreg.nonneg p).lt_of_ne fun hp => ?_⟩
  obtain ⟨w, s, hw, hsum, hs, -, hA⟩ := hρ
  -- a state of positive weight vanishes at `p`
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
    by_contra! h0
    obtain rfl : w = fun _ => 0 := funext fun k => le_antisymm (h0 k) (hw k)
    exact zero_ne_one (hasSum_zero.unique hsum)
  have hzero : VanishesAt p (s k).ψ := by
    refine vanishesAt_of_density_eq_zero hw (fun A hAm => ?_) hreg.locallyLipschitz.continuous
      hp.symm hk
    rw [setIntegral_congr_ae hAm (hae.mono fun _ hx _ => hx)]
    exact hA A hAm
  -- there are at least three electrons, and some nucleus is not at `p`
  have hcases : ¬ (n + 1 ≤ 2 ∨ ∀ a, mol.position a = p) := fun hc =>
    small mol n h (s k) (hs k) p hc hzero
  push Not at hcases
  obtain ⟨hn, a, ha⟩ := hcases
  -- move `p` to the origin, remove electrons, and take the formal solution
  have hloc := ((binding mol n h).2.2.1 (s k) (hs k)).recenter p
  obtain ⟨n', m, q, E', D, Ψ', e, 𝒞, hn', hloc', hzero', hesc, hq⟩ :=
    descent (mol.recenter p) a.pos (n + 1) _ _ 0 hn hloc hzero.recenter
  obtain ⟨b, hb, hsol⟩ :=
    formal (mol.recenter p) a.pos n' m q E' D Ψ' e 𝒞 hn' hloc' hzero' hesc hq
  have hnone := none (mol.recenter p) ⟨a, sub_ne_zero.2 ha⟩ b hb
  exact hsol.elim hnone.1 hnone.2

end MolecularGround
