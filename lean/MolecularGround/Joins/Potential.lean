module

public import MolecularGround.Statements.Potential

/-!
# The potential of a positive regular density from the statements of the potential half
-/

open MeasureTheory

public section

namespace MolecularGround

/-- The orbital equations depend on the potential only almost everywhere. -/
lemma SolvesOrbitalEquations.congr {N : ℕ} {ρ v v' : R3 → ℝ} {γ : DensityMatrix ℝ N}
    {g : ℕ → Fin 3 → R3 → ℝ} {F : Finset ℕ} {ε : ℕ → ℝ} {μ : ℝ}
    (h : SolvesOrbitalEquations ρ v γ g F ε μ) (hv : v' =ᵐ[volume] v) :
    SolvesOrbitalEquations ρ v' γ g F ε μ where
  density := h.density
  gradient := h.gradient
  kinetic := h.kinetic
  mem_iff := h.mem_iff
  energy_le := h.energy_le
  locallyIntegrable := h.locallyIntegrable.congr hv.symm
  bddAbove K hK := (h.bddAbove K hK).imp fun _ hC => by
    filter_upwards [hC, hv] with x hx hvx using hvx ▸ hx
  formula := h.formula.imp fun _ ⟨h1, h2⟩ => ⟨h1, by
    filter_upwards [h2, hv] with x hx hvx using hvx ▸ hx⟩
  equation i hi a ga ha hc hg := by
    rw [integral_congr_ae (f := fun x => v' x * (a x * γ.orbital i x))
      (g := fun x => v x * (a x * γ.orbital i x)) (hv.mono fun x hx => by simp only [hx])]
    exact h.equation i hi a ga ha hc hg
  lower_bound a ga ha hc hg := by
    rw [integral_congr_ae (f := fun x => v' x * a x ^ 2) (g := fun x => v x * a x ^ 2)
      (hv.mono fun x hx => by simp only [hx])]
    exact h.lower_bound a ga ha hc hg

/-- Every positive regular density of at least one electron has a potential in `𝒞₂`. It is regular,
and unique up to a constant among all potentials in `𝒞₂` that represent the density. -/
theorem exists_unique_potential (exist : OrbitalEquationsExist) (regular : PotentialRegular)
    (ground : OrbitalEquationsGiveGround) (unique : PotentialUnique) {mol : Molecule} {N : ℕ}
    (hN : 1 ≤ N) {ρ : R3 → ℝ} (hρ : IsRegularDensity mol N ρ) (hpos : ∀ x, 0 < ρ x) :
    ∃ v, InClosableClass ℝ v ∧ Represents ℝ N v ρ ∧ IsRegularPotential mol v ∧
      ∀ v', InClosableClass ℝ v' → Represents ℝ N v' ρ →
        ∃ c : ℝ, v' =ᵐ[volume] fun x => v x + c := by
  obtain ⟨v₀, γ, g, F, ε, μ, h₀⟩ := exist mol N ρ hN hρ hpos
  obtain ⟨⟨v, hv, hreg⟩, hcont, hne⟩ := regular mol N ρ v₀ γ g F ε μ hN hρ hpos h₀
  have h := h₀.congr hv
  have hc := hρ.locallyLipschitz.continuous
  obtain ⟨hclass, hground⟩ := ground mol N ρ v γ g F ε μ hc h hreg
  obtain ⟨T, hT⟩ := h.kinetic
  have hkin : γ.HasKineticEnergy T :=
    ⟨g, h.gradient, by simpa only [Real.norm_eq_abs, sq_abs] using hT⟩
  exact ⟨v, hclass, ⟨γ, hground, h.density, T, hkin⟩, hreg,
    fun v' => unique mol N ρ v v' γ g F ε μ hc hclass hground h hreg hcont hne⟩

end MolecularGround
