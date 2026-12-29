module

public import MolecularGround.Fractional.TrimerBridgeFrame
public import MolecularGround.Fractional.TrimerPhysicalLocalEquations

/-! A strict quantitative bridge separation forces a nonzero odd
zero-mode of the actual common representing potential. -/

open Filter MeasureTheory
open scoped Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- The weak Laplacian relation of the real zero-energy orbital. -/
theorem weakLaplacian_zeroOrbital {v u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (hv : LocallyIntegrable v volume) (h : IsOrbitalSolution v u du 0) :
    IsWeakLaplacian u (fun x => 2 * (v x * u x)) := by
  refine ⟨?_, ?_⟩
  · rw [locallyIntegrable_iff]
    intro K hK
    change Integrable (fun x => 2 * (v x * u x)) (volume.restrict K)
    refine (((hv.integrableOn_isCompact hK).smul_of_top_right
      (h.bounded K (Set.subset_univ K) hK)).const_mul 2).congr (ae_of_all _ fun x => ?_)
    change 2 * (u x * v x) = 2 * (v x * u x)
    rw [mul_comm (u x)]
  · intro η hη
    have hηL : IsLocalH1 Set.univ η (fun i => partialDeriv i η) := .of_contDiff hη.smooth
    have hEq := h.equation η _ hηL hη.compact
    have hi (i : Fin 3) : Integrable (fun x => partialDeriv i (partialDeriv i η) x * u x) :=
      ((hη.partialDeriv i).partialDeriv i).integrable_mul
        (h.hasH1Gradient.memLp.locallyIntegrable one_le_two)
    have hj (i : Fin 3) : Integrable (fun x => partialDeriv i η x * du i x) :=
      (hη.partialDeriv i).integrable_mul ((h.hasH1Gradient.memLp_gradient i).locallyIntegrable one_le_two)
    have hparts : (∫ x, u x * Δ η x) = -∫ x, ∑ i, partialDeriv i η x * du i x := by
      simp only [mul_comm (u _) _, laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => hi i, integral_finsetSum _ fun i _ => hj i,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => h.hasH1Gradient.weak _ (hη.partialDeriv i) i
    have hright : (∫ x, (2 * (v x * u x)) * η x) = 2 * ∫ x, v x * (η x * u x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hparts, hright]
    linarith

/-- The quantitative inputs distinguish the explicit trial upper bound
from the lower bound on even unit frames. Both use the same physical
root energy and actual cap. -/
structure BridgeEnergySeparation {D : ℝ} (g : EquilateralTrimer D) (ρ : R3 → ℝ)
    (ds : Fin 3 → R3 → ℝ) : Prop where
  bounds : ∃ upper lower : ℝ, upper < lower ∧
    (∃ (W' : R3 → OrbitalFactorSpace) (G' : Fin 3 → R3 → OrbitalFactorSpace) (K : ℝ),
      IsFactor W' G' ρ K ∧ 2 * K - (∫ x, ∑ i, ds i x ^ 2) ≤ upper) ∧
    (∀ (W : R3 → OrbitalFactorSpace) (dW : Fin 3 → R3 → OrbitalFactorSpace),
      IsLocalH1 Set.univ W dW → (∀ᵐ x, ‖W x‖ = 1) → W ∘ g.reflect =ᵐ[volume] W →
      (∀ z : OrbitalFactorSpace, Integrable (fun x => ρ x * ⟪z, W x⟫_ℝ ^ 2) ∧
        (∫ x, ρ x * ⟪z, W x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2) →
      Integrable (fun x => ρ x * ∑ i, ‖dW i x‖ ^ 2) → lower ≤ ∫ x, ρ x * ∑ i, ‖dW i x‖ ^ 2)

namespace EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The gap in weighted frame energy forces an occupied direction with
nonzero odd projection, hence a nonzero odd local zero-mode at the same
real zero-gauge potential. -/
theorem odd_zero_mode_of_bridge_separation {N T : ℝ} {ρ v : R3 → ℝ}
    {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε) (hρ : PositiveRegularDensity N ρ)
    (hN : 2 < N) (hN' : N < 4) (hρeven : ρ ∘ g.reflect =ᵐ[volume] ρ)
    (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {ds : Fin 3 → R3 → ℝ} (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (hBridge : BridgeEnergySeparation g ρ ds) :
    ∃ (u : R3 → ℝ) (du : Fin 3 → R3 → ℝ),
      IsOrbitalSolution v u du 0 ∧ IsWeakLaplacian u (fun x => 2 * (v x * u x)) ∧
      (∀ x, u (g.reflect x) = -u x) ∧ ¬ u =ᵐ[volume] 0 := by
  classical
  have hbreak : ∃ i, X.occupation i ≠ 0 ∧ ¬ X.orbital i ∘ g.reflect =ᵐ[volume] X.orbital i := by
    by_contra! hAll
    obtain ⟨W, dW, hSob, hUnit, hSym, hGram, hI, hMin⟩ :=
      g.exists_even_bridgeFrame_with_kinetic h hρ.continuous hρ.positive hρeven hρ.integral hs hAll
    obtain ⟨upper, lower, hlt, ⟨W', G', K, hTrial, hUpper⟩, hLower⟩ := hBridge.bounds
    exact hlt.not_ge ((hLower W dW hSob hUnit hSym hGram hI).trans
      ((hMin W' G' K hTrial).trans hUpper))
  obtain ⟨i, hi, he⟩ := hbreak
  obtain ⟨u, du, hsol, hodd, hne⟩ := g.odd_part_zero_mode h hρ.continuous hN hN' hv hvb hi he
  exact ⟨u, du, hsol, weakLaplacian_zeroOrbital h.locallyIntegrable hsol, hodd, hne⟩

/-- At physical mean `3-t`, the bridge gap produces the odd mode of the
actual mirror-even inverse obtained from the putative infinitesimal
representative. -/
theorem physical_odd_zero_mode_of_bridge {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {Γ : FockEnsemble} {ρ w : R3 → ℝ}
    (ground : Γ.IsGround g.molecule (3 - t)) (density : Γ.HasDensity ρ)
    (heven : ρ ∘ g.reflect =ᵐ[volume] ρ) (hw : InInfinitesimalClass w)
    (hrep : Represents (3 - t) w ρ)
    (hBridge : ∀ (r : R3 → ℝ) (ds : Fin 3 → R3 → ℝ), r =ᵐ[volume] ρ →
      PositiveRegularDensity (3 - t) r → HasH1Gradient (fun x => √(r x)) ds →
      BridgeEnergySeparation g r ds) :
    ∃ (r v u : R3 → ℝ) (du : Fin 3 → R3 → ℝ),
      r =ᵐ[volume] ρ ∧ PositiveRegularDensity (3 - t) r ∧ InInfinitesimalClass v ∧
      v ∘ g.reflect =ᵐ[volume] v ∧ IsOrbitalSolution v u du 0 ∧
      IsWeakLaplacian u (fun x => 2 * (v x * u x)) ∧
      (∀ x, u (g.reflect x) = -u x) ∧ ¬ u =ᵐ[volume] 0 := by
  obtain ⟨r, v, X, T, d, F, ε, hae, hr, hEq, _, _, hv, hvEven, hvb⟩ :=
    g.exists_even_real_zeroGauge_physical_inverse ht ht' ground density heven hw hrep
  have hρref : r ∘ g.reflect =ᵐ[volume] ρ ∘ g.reflect :=
    g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae hae
  have hre := hρref.trans (heven.trans hae.symm)
  obtain ⟨ds, hs⟩ := hr.root_gradient
  obtain ⟨u, du, hSol, hLap, hOdd, hNe⟩ := g.odd_zero_mode_of_bridge_separation
    hEq hr (by linarith) (by linarith) hre hvEven hvb hs (hBridge r ds hae hr hs)
  exact ⟨r, v, u, du, hae, hr, hv, hvEven, hSol, hLap, hOdd, hNe⟩

end EquilateralTrimer

end MolecularGround.Fractional
