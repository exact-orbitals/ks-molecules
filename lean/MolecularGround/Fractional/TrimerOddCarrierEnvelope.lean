module

public import MolecularGround.Fractional.TrimerOddAbsoluteGenerator

/-! The odd zero mode from the occupied projection carries an exact
bound in the physical density amplitude. -/

open Filter MeasureTheory Metric
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

private theorem occupied_orbital_envelope {N : ℝ} {ρ : R3 → ℝ} {X : DensityMatrix ℝ N}
    (hρ : X.HasDensity ρ) {i : ℕ} (hi : X.occupation i ≠ 0) :
    ∀ᵐ x, |X.orbital i x| ≤ √(ρ x) / √(X.occupation i) := by
  have hα : 0 < X.occupation i := (X.occupation_nonneg i).lt_of_ne' hi
  have hs := Real.sqrt_pos.2 hα
  filter_upwards [hρ] with x hx
  have hle := le_hasSum hx i fun j _ => mul_nonneg (X.occupation_nonneg j) (sq_nonneg _)
  have hsq : (√(X.occupation i) * |X.orbital i x|) ^ 2 ≤ ρ x := by
    rw [mul_pow, Real.sq_sqrt hα.le]
    simpa only [Real.norm_eq_abs] using hle
  exact (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact Real.le_sqrt_of_sq_le hsq)

/-- The nonzero odd projection of an occupied coordinate is a zero
mode and lies under a constant times the physical amplitude. -/
theorem odd_projection_zero_envelope {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε) (hρ : Continuous ρ)
    (hN : 2 < N) (hN' : N < 4) (hρeven : ρ ∘ g.reflect =ᵐ[volume] ρ)
    (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {i : ℕ} (hi : X.occupation i ≠ 0) (hNe : ¬ X.orbital i ∘ g.reflect =ᵐ[volume] X.orbital i) :
    ∃ (u : R3 → ℝ) (du : Fin 3 → R3 → ℝ) (C : ℝ), 0 < C ∧
      u = (fun x => X.orbital i x - X.orbital i (g.reflect x)) ∧
      IsOrbitalSolution v u du 0 ∧ (∀ x, u (g.reflect x) = -u x) ∧
      (¬ u =ᵐ[volume] 0) ∧ (∀ᵐ x, |u x| ≤ C * √(ρ x)) := by
  obtain ⟨j, _, _, hj, he⟩ := g.exists_filled_evenLowest h hρ hN hN' hv hvb
  have hiF : i ∉ F := fun hiF => hNe ((hj i ((h.filled i).1 hiF)).symm ▸ he)
  have hSol := h.isOrbitalSolution hρ hi
  rw [(h.energy i hi).2 hiF] at hSol
  let u : R3 → ℝ := fun x => X.orbital i x - X.orbital i (g.reflect x)
  have hα : 0 < √(X.occupation i) := Real.sqrt_pos.2 ((X.occupation_nonneg i).lt_of_ne' hi)
  refine ⟨u, _, 2 / √(X.occupation i), by positivity, rfl,
    orbitalSolution_sub h.locallyIntegrable hSol (g.orbitalSolution_mirror hv hSol), ?_, ?_, ?_⟩
  · intro x
    simp only [u, g.reflect_involutive]
    ring
  · intro hz
    exact hNe (hz.mono fun x hx => (sub_eq_zero.mp hx).symm)
  · have hU := occupied_orbital_envelope h.least.1 hi
    have hR := g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae hU
    filter_upwards [hU, hR, hρeven] with x hx hxr hs
    change ρ (g.reflect x) = ρ x at hs
    change |X.orbital i (g.reflect x)| ≤ √(ρ (g.reflect x)) / √(X.occupation i) at hxr
    rw [hs] at hxr
    refine (abs_sub _ _).trans ((add_le_add hx hxr).trans_eq ?_)
    ring

/-- The strict physical bridge gap gives an `H¹` positive Dirichlet
orbital in the common gauge, with the needed occupied density envelope. -/
theorem positive_dirichlet_generator_of_bridge {N T : ℝ} {ρ v : R3 → ℝ}
    {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε) (hρ : PositiveRegularDensity N ρ)
    (hN : 2 < N) (hN' : N < 4) (hρeven : ρ ∘ g.reflect =ᵐ[volume] ρ)
    (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {ds : Fin 3 → R3 → ℝ} (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (hBridge : BridgeEnergySeparation g ρ ds) :
    ∃ (H : R3 → ℝ) (dH : Fin 3 → R3 → ℝ) (C : ℝ), 0 < C ∧ HasH1Gradient H dH ∧
      LocallyMemLp Set.univ H ∞ ∧ HasWeakLaplacianIn g.positiveMirrorHalf H (fun x => 2 * (v x * H x)) ∧
      (∀ᵐ x, H x ≤ C * √(ρ x)) ∧
      ∀ a ∈ g.positiveMirrorHalf, ∃ R > 0, ∃ m > 0, ∀ᵐ x, x ∈ ball a R → m ≤ H x := by
  classical
  have hbreak : ∃ i, X.occupation i ≠ 0 ∧ ¬ X.orbital i ∘ g.reflect =ᵐ[volume] X.orbital i := by
    by_contra! hAll
    obtain ⟨W, dW, hSob, hUnit, hSym, hGram, hI, hMin⟩ :=
      g.exists_even_bridgeFrame_with_kinetic h hρ.continuous hρ.positive hρeven hρ.integral hs hAll
    obtain ⟨upper, lower, hlt, ⟨W', G', K, hTrial, hUpper⟩, hLower⟩ := hBridge.bounds
    exact hlt.not_ge ((hLower W dW hSob hUnit hSym hGram hI).trans
      ((hMin W' G' K hTrial).trans hUpper))
  obtain ⟨i, hi, hNe⟩ := hbreak
  obtain ⟨u, du, C, hC, _, hSol, hOdd, huNe, hCap⟩ :=
    g.odd_projection_zero_envelope h hρ.continuous hN hN' hρeven hv hvb hi hNe
  obtain ⟨H, hHE, ⟨dH, hH⟩, hLap, hPos⟩ :=
    g.positive_odd_generator_of_zero_mode h hρ.continuous hN hN' hv hvb hSol hOdd huNe
  refine ⟨H, dH, C, hC, hH, ?_, hLap, ?_, hPos⟩
  · rw [hHE]
    exact fun K hk hc => (hSol.bounded K hk hc).abs.indicator g.isOpen_positiveMirrorHalf.measurableSet.nullMeasurableSet
  · rw [hHE]
    filter_upwards [hCap] with x hx
    by_cases hxs : x ∈ g.positiveMirrorHalf
    · rwa [Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs]
      positivity

end MolecularGround.Fractional.EquilateralTrimer
