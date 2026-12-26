module

public import MolecularGround.Analysis.EnergyForm
public import MolecularGround.Analysis.OrbitalBounds
public import MolecularGround.Analysis.KineticChange

/-!
# The equations of the occupied orbitals

The tangent functional `ℓ` of the least kinetic energy at `ρ` gives the form
`q(a, b) = ½ ∫ ∇a·∇b - ℓ(a b / ρ)`. A change of finite rank of the minimizer is a competitor for a
density close to `ρ`, so it does not lower the trace of `q`. The finite rank variations then give
the equations of the occupied orbitals with `ℓ` in place of the potential
(`exists_formEquations`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround

/-- A continuous positive density of `N` electrons whose root is in `H¹`, with the gradient `ds`. -/
structure HasRootGradient (N : ℕ) (ρ : R3 → ℝ) (ds : Fin 3 → R3 → ℝ) : Prop where
  continuous : Continuous ρ
  pos : ∀ x, 0 < ρ x
  integrable : Integrable ρ
  integral : ∫ x, ρ x = N
  root : HasH1Gradient (fun x => √(ρ x)) ds

/-- The functional `ℓ` is a tangent functional of the least kinetic energy at `ρ`, with the
minimizer `γ`, and the occupied orbitals of `γ` satisfy the orbital equations for the form
`½ ∫ ∇a·∇b - ℓ(a b / ρ)`. -/
structure SolvesFormEquations {N : ℕ} (ρ : R3 → ℝ) (ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ) (γ : DensityMatrix ℝ N)
    (g : ℕ → Fin 3 → R3 → ℝ) (T : ℝ) (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ) : Prop where
  map_one : ℓ (fun _ => 1) = 0
  bounded : ∃ C, ∀ u g, IsRelativeVariation ρ u g → |ℓ u| ≤ C * variationSize ρ u g
  tangent : ∀ u g, IsRelativeVariation ρ u g → ∫ x, ρ x * u x = 0 → (∀ᵐ x, -1 ≤ u x) →
    ∀ (γ' : DensityMatrix ℝ N) (T' : ℝ), γ'.HasDensity (fun x => ρ x * (1 + u x)) →
      γ'.HasKineticEnergy T' → T + ℓ u ≤ T'
  density : γ.HasDensity ρ
  gradient : ∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i)
  kinetic : HasSum (fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T
  mem_iff : ∀ i, i ∈ F ↔ γ.occupation i = 2
  energy_le : ∀ i, γ.occupation i ≠ 0 → ε i ≤ μ ∧ (i ∉ F → ε i = μ)
  equation : ∀ i, γ.occupation i ≠ 0 → ∀ a ga C, HasH1Gradient a ga →
    (∀ᵐ x, a x ^ 2 ≤ C * ρ x) →
    1 / 2 * (∫ x, ∑ k, ga k x * g i k x) - ℓ (fun x => a x * γ.orbital i x / ρ x) =
      ε i * ∫ x, a x * γ.orbital i x
  lower_bound : ∀ a ga C, HasH1Gradient a ga → (∀ᵐ x, a x ^ 2 ≤ C * ρ x) →
    μ * (∫ x, a x ^ 2) + ∑ i ∈ F, (ε i - μ) * (∫ x, a x * γ.orbital i x) ^ 2 ≤
      1 / 2 * (∫ x, ∑ k, ga k x * ga k x) - ℓ fun x => a x * a x / ρ x

variable {N : ℕ} {ρ : R3 → ℝ}

/-- The product of two functions in `H¹` that are bounded by multiples of `√ρ`, divided by `ρ`. -/
lemma HasRootGradient.exists_variation {ds : Fin 3 → R3 → ℝ} (h : HasRootGradient N ρ ds)
    {a b : R3 → ℝ} {ga gb : Fin 3 → R3 → ℝ} {C C' : ℝ} (ha : HasH1Gradient a ga)
    (hb : HasH1Gradient b gb) (hC : ∀ᵐ x, a x ^ 2 ≤ C * ρ x) (hC' : ∀ᵐ x, b x ^ 2 ≤ C' * ρ x) :
    ∃ g, IsRelativeVariation ρ (fun x => a x * b x / ρ x) g :=
  exists_isRelativeVariation_mul_div h.root h.continuous.sqrt (fun x => Real.sqrt_pos.2 (h.pos x))
    (fun x => Real.sq_sqrt (h.pos x).le) ha hb (C := max C C')
    (hC.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.pos x).le))
    (hC'.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.pos x).le))

/-- **The equations of the occupied orbitals.** -/
theorem exists_formEquations (hB1 : TangentFunctional) (hB2 : FiniteRankVariations) (h1N : 1 ≤ N)
    {ds : Fin 3 → R3 → ℝ} (hds : HasRootGradient N ρ ds) :
    ∃ (ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ) (γ : DensityMatrix ℝ N) (g : ℕ → Fin 3 → R3 → ℝ) (T : ℝ)
      (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ), SolvesFormEquations ρ ℓ γ g T F ε μ := by
  obtain ⟨hρ, hρ0, hi, hN, hs⟩ := id hds
  obtain ⟨γ, T, ℓ, hγ, hT, hℓ1, hℓC, hℓ⟩ := hB1 N ρ h1N hρ hρ0 hi hN ⟨ds, hs⟩
  obtain ⟨q, hq⟩ := exists_energyForm ρ ℓ
  have hmem : ∀ {γ' : DensityMatrix ℝ N}, γ'.HasDensity ρ → γ'.HasKineticEnergy T →
      ∀ i, γ'.occupation i ≠ 0 → γ'.orbital i ∈ rootDomain ρ := fun h ⟨g, hg, _⟩ i hi =>
    ⟨⟨_, hg i hi⟩, _, h.orbital_sq_le hi⟩
  have hsymm : ∀ a ∈ rootDomain ρ, ∀ b ∈ rootDomain ρ, q a b = q b a := by
    rintro a ha b hb
    obtain ⟨⟨ga, hga⟩, -⟩ := id ha
    obtain ⟨⟨gb, hgb⟩, -⟩ := id hb
    rw [hq a ha b hb _ _ hga hgb, hq b hb a ha _ _ hgb hga]
    simp only [mul_comm]
  obtain ⟨γ', F, ε, μ, hrot, hε, heq, hlow⟩ := hB2 N γ (rootDomain ρ) q h1N
    (fun a ha => ha.1.elim fun _ h => h.memLp) (hmem hγ hT) hsymm fun m a b hab htr hcap => by
      choose ga hga using fun k => (hab k).1.1
      choose gb hgb using fun k => (hab k).2.1
      choose Ca hCa using fun k => (hab k).1.2
      choose Cb hCb using fun k => (hab k).2.2
      obtain ⟨γ₁, h1, h2⟩ := γ.exists_densityMatrix_add hγ hT hga hgb htr hcap
      -- the change of the density as a variation
      choose gv hgv using fun k => hds.exists_variation (hga k) (hgb k) (hCa k) (hCb k)
      have hu := (IsRelativeVariation.sum hρ hρ0 Finset.univ fun k _ => hgv k).const_mul 2
      have e1 : ∀ x, ρ x * (2 * ∑ k, a k x * b k x / ρ x) = 2 * ∑ k, a k x * b k x := fun x => by
        rw [mul_left_comm, Finset.mul_sum]
        simp only [mul_div_cancel₀ _ (hρ0 x).ne']
      have h4 := hℓ _ _ hu (by
          have i1 : ∀ k, Integrable fun x => a k x * b k x := fun k =>
            (hga k).memLp.integrable_mul (hgb k).memLp
          simp only [e1]
          rw [integral_const_mul, integral_finsetSum _ fun k _ => i1 k, htr, mul_zero]) (by
          filter_upwards [h1] with x hx
          have h5 := hx.nonneg fun j => mul_nonneg (γ₁.occupation_nonneg j) (sq_nonneg _)
          rw [← e1, show ∀ r : ℝ, ρ x + ρ x * r = ρ x * (1 + r) from fun r => by ring] at h5
          linarith [(mul_nonneg_iff_of_pos_left (hρ0 x)).1 h5]) γ₁ _ (by
          simpa only [mul_add, mul_one, e1] using h1) h2
      have h6 : ℓ (fun x => 2 * ∑ k, a k x * b k x / ρ x) =
          2 * ∑ k, ℓ fun x => a k x * b k x / ρ x := by
        rw [← map_sum, ← smul_eq_mul, ← map_smul]
        congr 1
        ext x
        simp
      simp only [hq _ (hab _).1 _ (hab _).2 _ _ (hga _) (hgb _)]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
  obtain ⟨g, hg, hT'⟩ := hrot.exists_gradient hT
  have hγ' := hrot.hasDensity hγ
  have hocc := hrot.2.1
  have hmem' := hmem hγ' ⟨g, hg, hT'⟩
  refine ⟨ℓ, γ', g, T, F, ε, μ, hℓ1, hℓC, hℓ, hγ', hg, hT', fun i => hocc ▸ hrot.1 i,
    fun i hi => hε i (hocc ▸ hi),
    fun i hi a ga C ha hC => ?_, fun a ga C ha hC => ?_⟩
  · have ha' : a ∈ rootDomain ρ := ⟨⟨ga, ha⟩, C, hC⟩
    rw [← heq i (hocc ▸ hi) a ha', hq a ha' _ (hmem' i hi) _ _ ha (hg i hi)]
  · have ha' : a ∈ rootDomain ρ := ⟨⟨ga, ha⟩, C, hC⟩
    rw [← hq a ha' a ha' _ _ ha ha]
    exact hlow a ha'

end MolecularGround
